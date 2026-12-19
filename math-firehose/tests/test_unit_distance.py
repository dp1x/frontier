"""Offline tests for counterexample/unit_distance.py (pure stdlib, exact arithmetic)."""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent / "counterexample"))

import unit_distance as ud


SQUARE = [[0, 0], [1, 0], [1, 1], [0, 1]]
EQUILATERAL_TRIANGLE = [[0, 0], [1, 0], [["1/2", 0], [0, "1/2"]]]
TRIANGLE_PLUS_CENTER = EQUILATERAL_TRIANGLE + [[["1/2", 0], [0, "1/6"]]]
# Two equilateral triangles sharing an edge: 5 unit distances, 1 long diagonal.
EQUILATERAL_RHOMBUS = [
    [0, 0],
    [1, 0],
    [["1/2", 0], [0, "1/2"]],
    [["3/2", 0], [0, "1/2"]],
]
# 2x1 rectangle plus centre: 4 pairs at sqrt(5)/2 but only 2 pairs at distance 1.
RECTANGLE_PLUS_CENTER = [[0, 0], [2, 0], [0, 1], [2, 1], [1, "1/2"]]


class RationalParsingTests(unittest.TestCase):
    def test_int_and_strings(self):
        self.assertEqual(ud.parse_rational(3), Fraction(3))
        self.assertEqual(ud.parse_rational("1/3"), Fraction(1, 3))
        self.assertEqual(ud.parse_rational("0.5"), Fraction(1, 2))
        self.assertEqual(ud.parse_rational(Fraction(7, 5)), Fraction(7, 5))

    def test_float_rejected_as_inexact(self):
        with self.assertRaises(ValueError) as ctx:
            ud.parse_rational(0.5)
        self.assertIn("inexact float", str(ctx.exception))

    def test_bool_rejected(self):
        with self.assertRaises(ValueError):
            ud.parse_rational(True)

    def test_bad_string(self):
        with self.assertRaises(ValueError):
            ud.parse_rational("sqrt(2)")

    def test_surd_coordinate_needs_surd_field(self):
        with self.assertRaises(ValueError):
            ud.parse_scalar([0, 1], surd_field=1)
        self.assertEqual(ud.parse_scalar([0, 1], surd_field=3), ud.Surd(0, 1, 3))


class SurdTests(unittest.TestCase):
    def test_normalisation(self):
        # sqrt(12) = 2*sqrt(3)
        self.assertEqual(ud.Surd(0, 1, 12), ud.Surd(0, 2, 3))
        self.assertEqual(hash(ud.Surd(0, 1, 12)), hash(ud.Surd(0, 2, 3)))

    def test_rational_surd_equals_fraction(self):
        value = ud.Surd(3, 0, 7)
        self.assertEqual(value, Fraction(3))
        self.assertEqual(hash(value), hash(Fraction(3)))

    def test_multiplication(self):
        value = ud.Surd(1, 1, 3)  # 1 + sqrt(3)
        self.assertEqual(value * value, ud.Surd(4, 2, 3))

    def test_mixed_fields_raise(self):
        with self.assertRaises(ValueError):
            ud.Surd(0, 1, 2) + ud.Surd(0, 1, 3)

    def test_reciprocal(self):
        value = ud.Surd(1, 1, 3)
        self.assertEqual(value * (1 / value), Fraction(1))


class DistanceTests(unittest.TestCase):
    def test_square_four_unit_distances(self):
        points = ud.parse_points(SQUARE, 1)
        histogram = ud.distance_multiplicities(points)
        self.assertEqual(histogram, {Fraction(1): 4, Fraction(2): 2})
        certificate = ud.certify(points)
        self.assertEqual(certificate["certified_lower_bound"], 4)
        self.assertEqual(certificate["lower_bound_claim"], "a(4) >= 4")
        self.assertEqual(certificate["max_distance_squared"], [Fraction(1)])

    def test_equilateral_triangle_three_unit_distances(self):
        points = ud.parse_points(EQUILATERAL_TRIANGLE, 3)
        histogram = ud.distance_multiplicities(points)
        self.assertEqual(histogram, {Fraction(1): 3})
        self.assertEqual(ud.certify(points)["certified_lower_bound"], 3)

    def test_triangle_plus_center_counts_max_not_sum(self):
        points = ud.parse_points(TRIANGLE_PLUS_CENTER, 3)
        histogram = ud.distance_multiplicities(points)
        # Three sides at 1 and three radii at 1/sqrt(3): the bound is 3, not 6.
        self.assertEqual(histogram, {Fraction(1): 3, Fraction(1, 3): 3})
        certificate = ud.certify(points)
        self.assertEqual(certificate["certified_lower_bound"], 3)
        self.assertEqual(len(certificate["max_distance_squared"]), 2)  # a tie

    def test_equilateral_rhombus_five_unit_distances(self):
        points = ud.parse_points(EQUILATERAL_RHOMBUS, 3)
        histogram = ud.distance_multiplicities(points)
        self.assertEqual(histogram, {Fraction(1): 5, Fraction(3): 1})
        self.assertEqual(ud.certify(points)["certified_lower_bound"], 5)
        self.assertEqual(ud.certify(points)["lower_bound_claim"], "a(4) >= 5")

    def test_max_class_can_beat_unit_distance(self):
        points = ud.parse_points(RECTANGLE_PLUS_CENTER, 1)
        histogram = ud.distance_multiplicities(points)
        self.assertEqual(
            histogram,
            {
                Fraction(4): 2,
                Fraction(1): 2,
                Fraction(5): 2,
                Fraction(5, 4): 4,
            },
        )
        certificate = ud.certify(points)
        # The most repeated distance is sqrt(5)/2, not the unit distance 1.
        self.assertEqual(certificate["certified_lower_bound"], 4)
        self.assertEqual(certificate["max_distance_squared"], [Fraction(5, 4)])
        report = ud.audit_config(
            {"points": RECTANGLE_PLUS_CENTER, "unit_distance_squared": 1}
        )
        self.assertEqual(report["unit_distance_count"], 2)
        self.assertEqual(report["certified_lower_bound"], 4)
        self.assertIn("another distance occurs more often", ud.format_report(report))

    def test_collinear_histogram(self):
        points = ud.parse_points([[0, 0], [1, 0], [2, 0]], 1)
        self.assertEqual(
            ud.distance_multiplicities(points), {Fraction(1): 2, Fraction(4): 1}
        )
        self.assertEqual(ud.certify(points)["certified_lower_bound"], 2)

    def test_single_and_double_point_bounds(self):
        self.assertEqual(
            ud.certify(ud.parse_points([[0, 0]], 1))["lower_bound_claim"], "a(1) >= 0"
        )
        self.assertEqual(
            ud.certify(ud.parse_points([[0, 0], [3, 4]], 1))["lower_bound_claim"],
            "a(2) >= 1",
        )

    def test_duplicate_points_rejected(self):
        points = ud.parse_points([[0, 0], [0, 0]], 1)
        with self.assertRaises(ValueError) as ctx:
            ud.distance_multiplicities(points)
        self.assertIn("coincide", str(ctx.exception))


class ExactSqrtTests(unittest.TestCase):
    def test_rational_perfect_square(self):
        self.assertEqual(ud.exact_sqrt(Fraction(9, 4)), Fraction(3, 2))

    def test_rational_non_square(self):
        self.assertIsNone(ud.exact_sqrt(Fraction(2)))

    def test_surd_perfect_square(self):
        value = ud.Surd(1, 1, 3)
        self.assertEqual(ud.exact_sqrt(value * value), value)

    def test_formatting(self):
        self.assertEqual(ud.format_distance_squared(Fraction(4)), "d^2 = 4 (d = 2)")
        self.assertIn("1.414214", ud.format_distance_squared(Fraction(2)))


class AuditConfigTests(unittest.TestCase):
    def test_unrealized_unit_distance_raises(self):
        with self.assertRaises(ValueError):
            ud.audit_config({"points": SQUARE, "unit_distance_squared": 3})

    def test_claim_requires_explicit_unit_distance(self):
        with self.assertRaises(ValueError):
            ud.audit_config({"points": SQUARE, "claimed_unit_distances": 4})

    def test_claim_verified(self):
        report = ud.audit_config(
            {
                "name": "square",
                "points": SQUARE,
                "unit_distance_squared": 1,
                "claimed_unit_distances": 4,
            }
        )
        self.assertTrue(report["claim_verified"])
        self.assertEqual(report["unit_distance_count"], 4)

    def test_claim_mismatch(self):
        report = ud.audit_config(
            {"points": SQUARE, "unit_distance_squared": 1, "claimed_unit_distances": 5}
        )
        self.assertFalse(report["claim_verified"])

    def test_empty_points_rejected(self):
        with self.assertRaises(ValueError):
            ud.audit_config({"points": []})


class MainTests(unittest.TestCase):
    def run_main(self, config, extra=()):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "config.json"
            path.write_text(json.dumps(config), encoding="utf-8")
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                code = ud.main([str(path), *extra])
            return code, out.getvalue(), err.getvalue()

    def test_square_report(self):
        code, out, err = self.run_main(
            {
                "name": "square",
                "points": SQUARE,
                "unit_distance_squared": 1,
                "claimed_unit_distances": 4,
            }
        )
        self.assertEqual(code, 0, err)
        self.assertIn("unit-distance audit: square", out)
        self.assertIn("a(4) >= 4", out)
        self.assertIn("x 4", out)
        self.assertIn("claimed 4 -> OK", out)

    def test_mismatch_exits_1(self):
        code, out, err = self.run_main(
            {"points": SQUARE, "unit_distance_squared": 1, "claimed_unit_distances": 5}
        )
        self.assertEqual(code, 1)
        self.assertIn("MISMATCH", out)

    def test_bad_config_exits_2(self):
        code, out, err = self.run_main({"points": SQUARE, "claimed_unit_distances": 4})
        self.assertEqual(code, 2)
        self.assertIn("unit_distance_squared", err)

    def test_json_output(self):
        code, out, err = self.run_main({"points": SQUARE}, ("--json",))
        self.assertEqual(code, 0, err)
        report = json.loads(out)
        self.assertEqual(report["certified_lower_bound"], 4)
        self.assertEqual(report["lower_bound_claim"], "a(4) >= 4")

    def test_invalid_json_exits_2(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.json"
            path.write_text("{not json", encoding="utf-8")
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                code = ud.main([str(path)])
            self.assertEqual(code, 2)


if __name__ == "__main__":
    unittest.main()
