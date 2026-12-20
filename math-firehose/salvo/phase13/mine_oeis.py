"""Rank OEIS open problems by tractability signatures (Phase 13 mining)."""

import json
import re

CACHE = r"R:\firehose\api-cache"
items = json.load(open(CACHE + r"\oeis-all.json", encoding="utf-8"))
open_items = [i for i in items if i.get("kind") == "open" and not i.get("solved")]

FAMOUS = re.compile(
    r"collatz|riemann|goldbach|twin prime|prime gap|legendre|abc conj|"
    r"erd(o|ő)s|jacobian|hirsch|hodge|navier|yang.mills|beal|sierpinski|"
    r"mersenne|fermat", re.I)
GOOD = [
    (r"recurren", 6), (r"generating function|g\.f\.", 6),
    (r"holonomic|d-finite", 5), (r"congruen", 4), (r"divisib", 4),
    (r"divides", 3), (r"a\(n\)\s*=", 3), (r"polynomial", 3), (r"identity", 3),
    (r"for all n|for every n", 2), (r"equals|equal to", 1),
    (r"partial sum|sum_", 2), (r"binomial", 2), (r"gcd", 3),
    (r"floor|ceil", 2), (r"linear", 2), (r"integer", 1), (r"mod ", 3),
]
HARD = [
    (r"primes?\b.*(infinit|arbitrar)", -4), (r"for all.*prime", -2),
    (r"asymptotic|approaches|density", -3), (r"irrational|transcend", -3),
    (r"always prime|is prime", -4), (r"no zero|zeros", -2),
]
rows = []
for it in open_items:
    text = (it.get("title") or "") + " " + (it.get("excerpt") or "")
    if FAMOUS.search(text):
        continue
    score = 0
    for pat, weight in GOOD:
        if re.search(pat, text, re.I):
            score += weight
    for pat, weight in HARD:
        if re.search(pat, text, re.I):
            score += weight
    rows.append((score, it["id"], it.get("title") or "",
                 (it.get("excerpt") or "")[:220]))
rows.sort(key=lambda row: (-row[0], row[1]))
for score, pid, title, excerpt in rows[:50]:
    print(f"{score:3d} {pid:40s} {title[:60]}")
    print(f"     {excerpt}")
    print()
json.dump([{"score": row[0], "id": row[1], "title": row[2],
            "excerpt": row[3]} for row in rows],
          open(CACHE + r"\oeis-ranked.json", "w", encoding="utf-8"), indent=1)
print("kept", len(rows), "of", len(open_items))
