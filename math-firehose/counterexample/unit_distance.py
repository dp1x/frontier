#!/usr/bin/env python3
"""Exact audit of unit-distance configurations for OEIS A186705.

A186705 is the Erdos unit-distance problem: a(n) is the maximum number of
occurrences of one and the same distance among all pairwise distances of n
points in the plane.  The known values start 0, 1, 3, 5, 7, 9, 12, ... (the
cached OEIS entry, consulted 2026-12-19, records exact values up to a(21);
arXiv:2412.11914 gives stronger upper bounds for a(22..30)).

What this tool certifies
------------------------
Given an explicit configuration of n points it computes every pairwise
squared distance in exact arithmetic, builds the distance-multiplicity
histogram and reports

    a(n) >= max over distance classes d of #{pairs at distance d}.

That is a *lower* bound certificate only.  Because multiplicities are
invariant under similarity, "unit distance" is not special: after scaling any
distance class can be made 1.  The correct certificate is therefore the
maximum multiplicity over classes -- never the sum of classes that merely
look equal, and never a unit-distance count that happens to be smaller than
another class.  Example: an equilateral triangle plus its centre has 3 pairs
at distance 1 and 3 pairs at distance 1/sqrt(3); the certified bound is 3,
not 6.  Example: a 2x1 rectangle plus its centre has 4 pairs at distance
sqrt(5)/2 but only 2 pairs at distance 1; the certified bound is 4.

What this tool cannot do
-----------------------
Upper bounds a(n) <= M require geometric arguments (incidence/crossing-number
bounds, case analysis, or the small-n arguments of Alexeev-Mixon-Parshall,
arXiv:2412.11914) -- no finite enumeration of configurations exhausts the
continuum of point sets in the plane.  In particular nauty ``geng``/``plantri``
are inapplicable here: they enumerate abstract graphs (or combinatorial
embeddings), while unit-distance realizability is a continuous metric
constraint on coordinates.  This tool does not enumerate anything; it audits
one supplied configuration.

Exactness
---------
Coordinates are exact rationals (int, Fraction, or strings accepted by
Fraction such as "1/2" or "0.5").  Inexact floats are rejected.  A config may
optionally declare one quadratic field ``"surd": d`` so that a coordinate
written ``[a, b]`` means a + b*sqrt(d) (d is squarefree-normalised); this is
the minimal extension needed to specify configurations such as an equilateral
triangle exactly.  Everything is pure Python stdlib.

Config format (JSON)
--------------------
{
  "name": "square",
  "points": [[0, 0], [1, 0], [1, 1], [0, 1]],
  "surd": 1,                          # optional, default 1 (rationals)
  "unit_distance_squared": 1,         # optional exact squared distance
  "claimed_unit_distances": 4        # optional; needs unit_distance_squared
}

Usage: python unit_distance.py config.json [--json]
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from fractions import Fraction
from itertools import combinations
from math import isqrt

__all__ = [
    "HONEST_NOTE",
    "Surd",
    "audit_config",
    "certify",
    "distance_multiplicities",
    "exact_sqrt",
    "format_distance_squared",
    "format_report",
    "main",
    "parse_point",
    "parse_points",
    "parse_rational",
    "parse_scalar",
    "squared_distance",
]

HONEST_NOTE = (
    "note: this certifies a LOWER bound only, from one explicit configuration. "
    "Upper bounds a(n) <= M require geometric arguments (incidence/crossing-number "
    "bounds or the small-n arguments of Alexeev-Mixon-Parshall, arXiv:2412.11914), "
    "not enumeration: no finite search exhausts point sets in the plane. nauty "
    "geng/plantri are inapplicable -- they enumerate abstract graphs, while "
    "unit-distance realizability is a continuous metric constraint on coordinates."
)


# ---------------------------------------------------------------------------
# Exact quadratic surds: a + b*sqrt(d)
# ---------------------------------------------------------------------------

def _squarefree_part(value: int) -> tuple[int, int]:
    """Return (squarefree, cofactor) with value == cofactor**2 * squarefree."""
    if value < 1:
        raise ValueError(f"surd radicand must be a positive integer, got {value}")
    squarefree, cofactor, rest, prime = 1, 1, value, 2
    while prime * prime <= rest:
        exponent = 0
        while rest % prime == 0:
            rest //= prime
            exponent += 1
        squarefree *= prime ** (exponent % 2)
        cofactor *= prime ** (exponent // 2)
        prime = 3 if prime == 2 else prime + 2
    if rest > 1:
        squarefree *= rest
    return squarefree, cofactor


class Surd:
    """Exact number a + b*sqrt(d), a and b Fractions, d squarefree positive int.

    ``Surd(a, 0, d)`` normalises to a purely rational value that compares and
    hashes equal to ``Fraction(a)``, so histogram keys can mix Fractions and
    Surds without loss.  Arithmetic between two non-rational Surds is defined
    only when they share the same squarefree radicand (one quadratic field per
    configuration).
    """

    __slots__ = ("a", "b", "d")

    def __init__(self, a=0, b=0, d=1) -> None:
        a, b, d = Fraction(a), Fraction(b), int(d)
        if d < 1:
            raise ValueError(f"surd radicand must be a positive integer, got {d}")
        if b != 0:
            d, cofactor = _squarefree_part(d)
            b *= cofactor
        else:
            d = 1
        self.a, self.b, self.d = a, b, d

    # -- comparisons ------------------------------------------------------
    def __eq__(self, other):
        if isinstance(other, Surd):
            if self.a != other.a or self.b != other.b:
                return False
            return self.b == 0 or self.d == other.d
        if isinstance(other, (int, Fraction)):
            return self.b == 0 and self.a == Fraction(other)
        return NotImplemented

    def __hash__(self) -> int:
        if self.b == 0:
            return hash(self.a)
        return hash((self.a, self.b, self.d))

    def __bool__(self) -> bool:
        return self.a != 0 or self.b != 0

    # -- arithmetic -------------------------------------------------------
    def _field(self, other: "Surd") -> int:
        if self.b == 0:
            return other.d
        if other.b == 0:
            return self.d
        if self.d != other.d:
            raise ValueError(
                f"cannot mix quadratic fields Q(sqrt({self.d})) and Q(sqrt({other.d}))"
            )
        return self.d

    def __add__(self, other):
        if isinstance(other, Surd):
            d = self._field(other)
            return Surd(self.a + other.a, self.b + other.b, d)
        if isinstance(other, (int, Fraction)):
            return Surd(self.a + other, self.b, self.d)
        return NotImplemented

    __radd__ = __add__

    def __neg__(self) -> "Surd":
        return Surd(-self.a, -self.b, self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        if isinstance(other, Surd):
            d = self._field(other)
            if self.b == 0:
                return Surd(self.a * other.a, self.a * other.b, d)
            if other.b == 0:
                return Surd(other.a * self.a, other.a * self.b, d)
            return Surd(
                self.a * other.a + self.b * other.b * d,
                self.a * other.b + self.b * other.a,
                d,
            )
        if isinstance(other, (int, Fraction)):
            return Surd(self.a * other, self.b * other, self.d)
        return NotImplemented

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, (int, Fraction)):
            return Surd(self.a / other, self.b / other, self.d)
        if isinstance(other, Surd):
            denominator = other.a * other.a - other.b * other.b * other.d
            if denominator == 0:
                raise ZeroDivisionError("division by zero surd")
            quotient = self * Surd(other.a, -other.b, other.d)
            return quotient / denominator
        return NotImplemented

    def __rtruediv__(self, other):
        return Surd(other) / self

    # -- display ----------------------------------------------------------
    def __float__(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(self.d)

    def __str__(self) -> str:
        if self.b == 0:
            return str(self.a)
        term = f"sqrt({self.d})"
        if self.b == -1:
            body = f"-{term}"
        elif self.b == 1:
            body = term
        else:
            body = f"{self.b}*{term}"
        if self.a == 0:
            return body
        return f"{self.a} + {body}"

    def __repr__(self) -> str:
        return f"Surd({self.a!r}, {self.b!r}, {self.d!r})"


# ---------------------------------------------------------------------------
# Parsing exact coordinates
# ---------------------------------------------------------------------------

def parse_rational(raw) -> Fraction:
    """Exact Fraction from int / Fraction / decimal-or-fraction string.

    Floats are rejected: a JSON ``0.1`` is the binary double nearest 0.1, not
    the rational 1/10, and silently accepting it would undermine exactness.
    """
    if isinstance(raw, bool):
        raise ValueError("booleans are not coordinates")
    if isinstance(raw, Fraction):
        return raw
    if isinstance(raw, int):
        return Fraction(raw)
    if isinstance(raw, float):
        raise ValueError(
            f"inexact float coordinate {raw!r}; pass an exact string like "
            '"0.5" or "1/2" instead'
        )
    if isinstance(raw, str):
        try:
            return Fraction(raw)
        except (ValueError, ZeroDivisionError):
            raise ValueError(f"cannot parse an exact rational from {raw!r}") from None
    raise ValueError(
        f"unsupported coordinate {raw!r}: use an int, a rational string, "
        "or [a, b] for a surd coordinate"
    )


def parse_scalar(raw, surd_field: int = 1):
    """Parse one exact scalar: rational, or ``[a, b]`` meaning a + b*sqrt(d)."""
    if isinstance(raw, (list, tuple)):
        if len(raw) != 2:
            raise ValueError(f"surd coordinate must be [a, b], got {raw!r}")
        a, b = parse_rational(raw[0]), parse_rational(raw[1])
        if surd_field == 1:
            if b != 0:
                raise ValueError(
                    f"coordinate {raw!r} has a surd part but the config does not "
                    "declare a 'surd' field"
                )
            return a
        return Surd(a, b, surd_field)
    return parse_rational(raw)


def parse_point(raw, surd_field: int = 1) -> tuple:
    """Parse one ``[x, y]`` point into a pair of exact coordinates."""
    if not isinstance(raw, (list, tuple)) or len(raw) != 2:
        raise ValueError(f"point must be a pair [x, y], got {raw!r}")
    return (parse_scalar(raw[0], surd_field), parse_scalar(raw[1], surd_field))


def parse_points(raw_points, surd_field: int = 1) -> tuple:
    """Parse a sequence of points; require at least one point."""
    if not isinstance(raw_points, (list, tuple)) or not raw_points:
        raise ValueError("'points' must be a non-empty list of [x, y] pairs")
    return tuple(parse_point(raw, surd_field) for raw in raw_points)


# ---------------------------------------------------------------------------
# Exact distance multiplicities and certification
# ---------------------------------------------------------------------------

def _exact(value):
    """Coerce int to Fraction; pass through Fraction/Surd; reject everything else."""
    if isinstance(value, bool):
        raise ValueError("booleans are not coordinates")
    if isinstance(value, int):
        return Fraction(value)
    if isinstance(value, (Fraction, Surd)):
        return value
    raise TypeError(
        f"coordinate must be int, Fraction or Surd, got {type(value).__name__}"
    )


def squared_distance(p, q):
    """Exact squared Euclidean distance between two points."""
    dx = _exact(p[0]) - _exact(q[0])
    dy = _exact(p[1]) - _exact(q[1])
    return dx * dx + dy * dy


def distance_multiplicities(points) -> dict:
    """Map each squared distance to the number of point pairs realizing it.

    Coincident points are rejected: distance 0 would otherwise dominate the
    histogram and could be mistaken for a unit-distance certificate.
    """
    points = tuple(points)
    histogram: dict = {}
    for i, j in combinations(range(len(points)), 2):
        squared = squared_distance(points[i], points[j])
        if squared == 0:
            raise ValueError(
                f"points {i} and {j} coincide; distance 0 is not a valid "
                "unit-distance certificate"
            )
        histogram[squared] = histogram.get(squared, 0) + 1
    return histogram


def certify(points) -> dict:
    """Certified lower bound a(n) >= max distance multiplicity."""
    points = tuple(points)
    n = len(points)
    histogram = distance_multiplicities(points)
    if histogram:
        bound = max(histogram.values())
        best = sorted((q for q, count in histogram.items() if count == bound), key=float)
    else:
        bound, best = 0, []
    return {
        "n": n,
        "histogram": histogram,
        "certified_lower_bound": bound,
        "max_distance_squared": best,
        "lower_bound_claim": f"a({n}) >= {bound}",
    }


def exact_sqrt(value):
    """Exact square root of a non-negative rational or Surd, else None."""
    if isinstance(value, Fraction):
        if value < 0:
            return None
        numerator, denominator = value.numerator, value.denominator
        root_num, root_den = isqrt(numerator), isqrt(denominator)
        if root_num * root_num == numerator and root_den * root_den == denominator:
            return Fraction(root_num, root_den)
        return None
    if isinstance(value, Surd):
        if value.b == 0:
            return exact_sqrt(value.a)
        # (x + y*sqrt(d))^2 = a + b*sqrt(d): u=x^2, v=y^2*d solve
        # u + v = a, u*v = b^2/4  ->  u = (a +/- sqrt(a^2 - b^2 d)) / 2.
        discriminant = value.a * value.a - value.b * value.b * value.d
        root = exact_sqrt(discriminant)
        if root is None:
            return None
        for u in ((value.a + root) / 2, (value.a - root) / 2):
            if u <= 0:
                continue
            x = exact_sqrt(u)
            if x is None or x == 0:
                continue
            y = value.b / (2 * x)
            if y * y * value.d == value.a - u:
                return Surd(x, y, value.d)
        return None
    raise TypeError(f"exact_sqrt expects Fraction or Surd, got {type(value).__name__}")


def format_distance_squared(value) -> str:
    """Human-readable ``d^2 = ... (d = ...)`` with exact root when available."""
    root = exact_sqrt(value)
    if root is not None:
        return f"d^2 = {value} (d = {root})"
    approximate = math.sqrt(max(0.0, float(value)))
    return f"d^2 = {value} (d ~ {approximate:.6f})"


# ---------------------------------------------------------------------------
# Config audit
# ---------------------------------------------------------------------------

def audit_config(config) -> dict:
    """Audit one JSON config object; returns a report dict.

    Raises ValueError for malformed configs or unrealized claimed distances.
    """
    if not isinstance(config, dict):
        raise ValueError("config must be a JSON object")
    surd_field = config.get("surd", 1)
    if isinstance(surd_field, bool) or not isinstance(surd_field, int) or surd_field < 1:
        raise ValueError(f"'surd' must be a positive integer, got {surd_field!r}")
    if "points" not in config:
        raise ValueError("config must contain 'points'")

    points = parse_points(config["points"], surd_field)
    report: dict = {"name": config.get("name"), "surd_field": surd_field}
    report.update(certify(points))
    histogram = report["histogram"]

    explicit_unit = "unit_distance_squared" in config
    if explicit_unit:
        unit_squared = parse_scalar(config["unit_distance_squared"], surd_field)
        if unit_squared not in histogram:
            raise ValueError(
                f"unit_distance_squared {unit_squared} is not realized by any pair"
            )
        unit_count = histogram[unit_squared]
    elif report["max_distance_squared"]:
        unit_squared = report["max_distance_squared"][0]
        unit_count = report["certified_lower_bound"]
    else:
        unit_squared, unit_count = None, 0
    report["unit_distance_squared"] = unit_squared
    report["unit_distance_count"] = unit_count

    if "claimed_unit_distances" in config:
        claim = config["claimed_unit_distances"]
        if isinstance(claim, bool) or not isinstance(claim, int) or claim < 0:
            raise ValueError(
                f"'claimed_unit_distances' must be a non-negative integer, got {claim!r}"
            )
        if not explicit_unit:
            raise ValueError(
                "'claimed_unit_distances' requires an explicit 'unit_distance_squared'"
            )
        report["claimed_unit_distances"] = claim
        report["claim_verified"] = unit_count == claim
    return report


def format_report(report: dict) -> str:
    """Render an audit report as text."""
    lines = []
    name = report.get("name")
    lines.append("unit-distance audit" + (f": {name}" if name else ""))
    n = report["n"]
    surd_field = report.get("surd_field", 1)
    field = "Q" if surd_field == 1 else f"Q(sqrt({surd_field}))"
    lines.append(f"  n = {n} point(s), field = {field}, {n * (n - 1) // 2} pair(s)")

    histogram = report["histogram"]
    if not histogram:
        lines.append("  no pairs (n < 2); histogram empty")
    else:
        lines.append(
            f"  squared-distance multiplicity histogram "
            f"({len(histogram)} distinct distance(s)):"
        )
        entries = sorted(histogram.items(), key=lambda item: (-item[1], float(item[0])))
        for squared, count in entries:
            marker = " *" if count == report["certified_lower_bound"] else ""
            lines.append(f"    {format_distance_squared(squared):<46} x {count}{marker}")

    lines.append(f"  certified lower bound: {report['lower_bound_claim']}")

    unit_squared = report.get("unit_distance_squared")
    if unit_squared is not None:
        line = (
            f"  unit distance d^2 = {unit_squared}: "
            f"{report['unit_distance_count']} occurrence(s)"
        )
        if "claimed_unit_distances" in report:
            verdict = "OK" if report["claim_verified"] else "MISMATCH"
            line += f"; claimed {report['claimed_unit_distances']} -> {verdict}"
        lines.append(line)
        if report["unit_distance_count"] < report["certified_lower_bound"]:
            lines.append(
                "  note: another distance occurs more often; the certified bound "
                "uses the maximum, not the unit count"
            )

    if len(report.get("max_distance_squared", [])) > 1:
        lines.append(
            "  note: the maximum multiplicity is tied between several distances; "
            "ties are not summed"
        )
    lines.append(HONEST_NOTE)
    return "\n".join(lines)


def _jsonable(value):
    """Convert Fraction/Surd values and dict keys to JSON-safe strings."""
    if isinstance(value, dict):
        return {str(key): _jsonable(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_jsonable(item) for item in value]
    if isinstance(value, (Fraction, Surd)):
        return str(value)
    return value


def main(argv=None) -> int:
    """CLI: audit a JSON config, print the report, exit 1 on a failed claim."""
    parser = argparse.ArgumentParser(
        description=(
            "Exact unit-distance audit for OEIS A186705: certifies lower bounds "
            "from an explicit configuration. Upper bounds need geometric "
            "arguments, not enumeration (geng/plantri do not apply)."
        )
    )
    parser.add_argument("config", help="JSON config path, or - for stdin")
    parser.add_argument(
        "--json", action="store_true", help="print the machine-readable report"
    )
    args = parser.parse_args(argv)

    try:
        if args.config == "-":
            config = json.load(sys.stdin)
        else:
            with open(args.config, encoding="utf-8") as handle:
                config = json.load(handle)
        report = audit_config(config)
    except (OSError, json.JSONDecodeError, ValueError, TypeError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    if args.json:
        print(json.dumps(_jsonable(report), indent=2))
    else:
        print(format_report(report))
    return 0 if report.get("claim_verified", True) else 1


if __name__ == "__main__":
    sys.exit(main())
