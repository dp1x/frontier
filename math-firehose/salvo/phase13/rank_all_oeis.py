"""Fetch details for every OEIS problem and rank Lean-tractable statements.

Rejects roots with existing work (solution, steps) and `.answer` placeholders;
prefers short closed statements (recurrences, congruences, gcd/fib/choose
identities) over prime/Filters/analysis.
"""

import json
import re
import time
import urllib.request

CACHE = r"R:\firehose\api-cache"
items = json.load(open(CACHE + r"\oeis-all.json", encoding="utf-8"))

EASY = [(r"Fib", 4), (r"choose", 4), (r"gcd", 4), (r"ModEq|≡|\[MOD", 4),
        (r"sum_|∑", 3), (r"= a \(n\)|= a \(n \+ 1\)", 4), (r"∀ n : ℕ", 1),
        (r"Nat.digits|digits", 2), (r"pow", 1), (r"odd|even|Odd|Even", 2),
        (r"tau|σ|divisors|divisor", 2), (r"xor|^^^", 2), (r"∏", 2)]
HARD = [(r"Prime", -5), (r"∀ᶠ|Filter|atTop|Tendsto|=O\[", -6), (r"sInf", -4),
        (r"\.answer", -12), (r"ℝ|ℂ|Complex|Real\.", -6), (r"irreducible|Irreducible", -6),
        (r"∃ infinitely|Infinite", -4), (r"ζ|riemann|Riemann", -8),
        (r"Nat\.nth|nth", -2), (r"Collatz", -8), (r"Prime ", -5)]

rows = []
fails = []
for it in items:
    pid = it["id"]
    path = CACHE + rf"\detail-{pid}.json"
    try:
        data = json.load(open(path, encoding="utf-8"))
    except FileNotFoundError:
        try:
            with urllib.request.urlopen(
                    f"https://lefttosolve.com/api/problems/{pid}", timeout=30) as r:
                data = json.loads(r.read().decode("utf-8"))
        except Exception as exc:  # noqa: BLE001
            fails.append((pid, str(exc)))
            continue
        open(path, "w", encoding="utf-8").write(json.dumps(data, indent=1))
        time.sleep(0.25)
    if data.get("solution") is not None or data.get("steps"):
        continue
    lean = data.get("lean") or ""
    if "sorry" in lean:
        continue
    score = 0
    for pat, w in EASY:
        if re.search(pat, lean):
            score += w
    for pat, w in HARD:
        if re.search(pat, lean):
            score += w
    rows.append({"id": pid, "kind": data.get("kind"), "decl": data.get("decl"),
                 "title": data.get("title"), "lean": lean, "score": score,
                 "file": data.get("file"), "ref": data.get("ref")})
rows.sort(key=lambda r: (-r["score"], len(r["lean"]), r["id"]))
json.dump(rows, open(CACHE + r"\oeis-clean-ranked.json", "w", encoding="utf-8"),
          indent=1)
print("clean roots:", len(rows), "detail failures:", len(fails))
for r in rows[:45]:
    print(f"{r['score']:3d} {r['kind']:7s} {r['id']:36s} {str(r['title'])[:40]}")
    print("     " + " ".join(r["lean"].split())[:170])
