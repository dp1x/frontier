"""Extract and verify the RFC 9052 text the duplicate-label verdict rests on.

Inputs:
  - the fetched primary source (evidence/cose/rfc9052.txt), whose size and
    SHA-256 are recorded in the report;
  - the repository's recorded section fixture (tools/fixtures/rfc_sections.yaml),
    which carries its own provenance (url, recorded_at, body_sha256).

The script prints §9 and the §3 label paragraph verbatim, and checks that the
fixture's §9 text is a verbatim substring of the fetched document after
whitespace normalisation.  A quotation used in a verdict should be checked
against the primary source, not against a previous quotation of it.
"""

from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

import yaml

HERE = Path(__file__).parent
DEFAULT_FETCH = (
    r"C:\Users\Dhane\Frontier\operations\archive\2026-11-25\evidence\cose\rfc9052.txt"
)
FETCHED = Path(sys.argv[1] if len(sys.argv) > 1 else DEFAULT_FETCH)
FIXTURE = HERE.parent.parent / "tools" / "fixtures" / "rfc_sections.yaml"

# Each entry is split across source lines only at a word boundary; the trailing
# space is part of the fragment, so the concatenation is the verbatim phrase.
REQUIRED_PHRASES = (
    "Applications MUST NOT generate messages with the same label used "
    "twice as a key in a single map",
    "Applications MUST NOT parse and process messages with the same label "
    "used twice as a key in a single map",
    "Applications can enforce the parse-and-process requirement by using "
    "parsers that will fail the parse step",
    "Labels in each of the maps MUST be unique",
    "if a label appears multiple times, the message MUST be rejected as malformed",
    "Recipients MUST accept both a zero-length byte string and a zero-length "
    "map encoded in a byte string",
    "In a CBOR map defined by this specification, the presence a label that "
    "is neither a text string nor an integer is an error",
    "Applications can either fail processing or process messages by ignoring "
    "incorrect labels",
    "The protected attributes from the body structure, encoded in a bstr type",
    "If there are no protected attributes, a zero-length byte string is used",
    "the version used in the serialization structures for cryptographic computation",
    "this will result in a failure to verify unless the re-encoded byte "
    "string is identical to the decoded byte string",
)


def _normalise(text: str) -> str:
    # RFC text is line-wrapped at 72 columns and hyphenates across lines
    # ("zero-\n      length"); undo that before collapsing whitespace, or a
    # verbatim phrase test fails on the layout rather than on the wording.
    text = text.replace("\r\n", "\n")
    text = re.sub(r"-\n\s*", "-", text)
    return re.sub(r"\s+", " ", text).strip()


def _section(text: str, heading: str, next_heading: str) -> str:
    """Body section text: the heading at column 0, up to the next body heading."""
    start = text.index("\n" + heading + "\n") + 1
    end = text.index("\n" + next_heading + "\n", start) + 1
    return text[start:end]


def main() -> int:
    raw_bytes = FETCHED.read_bytes()
    raw = raw_bytes.decode("utf-8", errors="replace").replace("\r\n", "\n")
    print("source:", FETCHED)
    print("bytes:", len(raw_bytes), "sha256:", hashlib.sha256(raw_bytes).hexdigest())

    section9 = _section(
        raw, "9.  CBOR Encoding Restrictions", "10.  Application Profiling Considerations"
    )
    section3 = _section(raw, "3.  Header Parameters", "3.1.  Common COSE Header Parameters")

    print("\n--- RFC 9052 §9 (verbatim) ---")
    print(section9.strip())

    marker = "Labels in each of the maps MUST be unique."
    label_start = section3.index(marker)
    label_end = section3.index("bucket.", label_start) + len("bucket.")
    labels = section3[label_start:label_end]
    print("\n--- RFC 9052 §3, label paragraph (verbatim) ---")
    print(labels.strip())

    fixture = yaml.safe_load(FIXTURE.read_text(encoding="utf-8"))
    recorded = next(source for source in fixture["sources"] if source["rfc"] == 9052)
    fixture_text = recorded["sections"]["9"]
    print("\n--- fixture provenance ---")
    print("url:", recorded["url"], "recorded_at:", recorded["recorded_at"])
    print("body_bytes:", recorded["body_bytes"], "body_sha256:", recorded["body_sha256"])
    print(
        "fixture §9 is a verbatim substring of the fetched text:",
        _normalise(fixture_text) in _normalise(raw),
    )
    missing = [
        phrase
        for phrase in REQUIRED_PHRASES
        if _normalise(phrase) not in _normalise(raw)
    ]
    print("phrases not found verbatim:", missing or "none")
    return 0 if not missing else 1


if __name__ == "__main__":
    raise SystemExit(main())
