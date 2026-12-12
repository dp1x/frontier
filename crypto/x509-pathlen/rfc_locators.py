"""Byte-accurate locators for the RFC 5280 quotations used by the x509 report.

Why this exists
---------------
The first version of the report cited ``str.splitlines()`` indices as "file
lines".  RFC 5280's text contains 151 form-feed (``\\x0c``) page breaks, and
``str.splitlines()`` splits on those as well as on ``\\n``, so every index was
inflated -- by 73 lines at section 6.1 and by 89 by section 6.2.  A locator that
resolves to the wrong place is the same defect class this repository treats as a
false citation, and ``tests/test_x509_pathlen_citations.py`` cannot catch it
because it checks only that the fragment is present somewhere.

This module recomputes every locator from the raw bytes:

  * ``lf_line``  -- 1-based line number counting ONLY ``\\n``;
  * ``page``     -- 1-based printed page, derived from form feeds;
  * ``bytes``    -- [start, end) offsets of the matched span in the raw file.

Matching is whitespace-insensitive (the RFC re-wraps at column 68) but
otherwise literal, so a match is evidence the text is present and a locator is
evidence of where.

Usage::

    python crypto/x509-pathlen/rfc_locators.py --rfc <rfc5280.txt> [--out <tsv>]
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

#: (section, opening words, closing words).  The opening words must be unique in
#: the document; the closing words bound the quotation.  Both are verbatim from
#: the hash-verified text, apart from whitespace collapsing.
QUOTATIONS = (
    ("6.1 self-issued definition",
     "A certificate is self-issued if the same DN appears in the subject",
     "not counted when evaluating path length or name constraints."),
    ("6.1 step (3) excludes the final certificate",
     "This section presents the algorithm in four basic steps: (1)",
     "Step (3) is performed for all certificates in the path except the final certificate."),
    ("6.1 trust anchor is not a path member",
     "When the trust anchor is provided in the form of a self-signed certificate",
     "is not included as part of the prospective certification path."),
    ("6.1.1 (k) max_path_length initialisation",
     "max_path_length:  this integer is initialized to n",
     "field within the basic constraints extension of a CA certificate."),
    ("6.1.4 (l) decrement",
     "(l)  If the certificate was not self-issued, verify that",
     "max_path_length by 1."),
    ("6.1.4 (m) clamp",
     "(m)  If pathLenConstraint is present in the certificate and is",
     "of pathLenConstraint."),
    ("6.1 equivalence obligation",
     "A conforming implementation MUST include an X.509 path processing procedure",
     "functionally equivalent to the external behavior of this algorithm."),
    ("6 preamble same results",
     "These procedures are based upon the ISO/IEC/ITU-T definition.",
     "required to use the specified procedures."),
    ("6 preamble constraints clause",
     "The algorithm requires the public key of the CA, the CA's name",
     "constraints upon the set of paths that may be validated using this key."),
    ("6.2 MAY augment",
     "An implementation MAY augment the algorithm presented in Section 6.1",
     "defines the minimum conditions for a path to be considered valid."),
    ("6.2 anchor extensions free to process",
     "Implementations that use self-signed certificates to specify trust",
     "anchor information are free to process or ignore such information."),
    ("4.2.1.9 non-self-issued intermediates",
     "In this case, it gives the maximum number of non-self-issued",
     "but it can be a CA certificate.)"),
    ("4.2.1.9 absent field",
     "Where pathLenConstraint does not appear, no limit is imposed.",
     "Where pathLenConstraint does not appear, no limit is imposed."),
)


def _pattern(opening: str, closing: str) -> re.Pattern[str]:
    """Whitespace-insensitive matcher from the opening words to the closing words.

    No whitespace is required at the joins: the RFC's line breaks are arbitrary,
    and the character after an opening phrase is often punctuation
    ("...initialized to n,"), so requiring a space there would reject a text that
    is present -- the same class of mistake as the splitlines() locators.
    """
    def words(text: str) -> str:
        return r"\s+".join(re.escape(w) for w in text.split())

    if opening == closing:
        return re.compile(words(opening), re.DOTALL)
    return re.compile(words(opening) + r".{0,4000}?" + words(closing), re.DOTALL)


def locate(text: str, opening: str, closing: str) -> tuple[int, int] | None:
    match = _pattern(opening, closing).search(text)
    if match is None:
        return None
    return match.start(), match.end()


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rfc", required=True)
    parser.add_argument("--out")
    args = parser.parse_args()

    raw = Path(args.rfc).read_bytes()
    text = raw.decode("utf-8")
    print(f"rfc bytes={len(raw)} lf_lines={text.count(chr(10))} "
          f"form_feeds={text.count(chr(12))} splitlines_entries={len(text.splitlines())}")
    print(f"{'section':<44} {'lf_lines':>11} {'page':>5} {'bytes':>18}")

    rows = ["section\tlf_line_start\tlf_line_end\tpage\tbyte_start\tbyte_end\topening\tclosing"]
    problems = 0
    for section, opening, closing in QUOTATIONS:
        span = locate(text, opening, closing)
        if span is None:
            print(f"{section:<44} NOT FOUND")
            problems += 1
            continue
        start, end = span
        lf_start = text.count("\n", 0, start) + 1
        lf_end = text.count("\n", 0, end) + 1
        page = text.count("\x0c", 0, start) + 1
        print(f"{section:<44} {f'{lf_start}-{lf_end}':>11} {page:>5} {start:>8}..{end:<8}")
        rows.append(f"{section}\t{lf_start}\t{lf_end}\t{page}\t{start}\t{end}\t"
                    f"{opening}\t{closing}")

    if args.out:
        Path(args.out).write_text("\n".join(rows) + "\n", encoding="utf-8")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
