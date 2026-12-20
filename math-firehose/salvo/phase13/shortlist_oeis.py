"""Fetch OEIS problem details and keep only roots with no existing work."""

import json
import time
import urllib.request

CACHE = r"R:\firehose\api-cache"
ranked = json.load(open(CACHE + r"\oeis-ranked.json", encoding="utf-8"))

kept = []
detail_fail = []
for row in ranked[:70]:
    pid = row["id"]
    path = CACHE + rf"\detail-{pid}.json"
    try:
        data = json.load(open(path, encoding="utf-8"))
    except FileNotFoundError:
        url = f"https://lefttosolve.com/api/problems/{pid}"
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                data = json.loads(response.read().decode("utf-8"))
        except Exception as exc:  # noqa: BLE001 - report, never hide
            detail_fail.append((pid, str(exc)))
            continue
        open(path, "w", encoding="utf-8").write(json.dumps(data, indent=1))
        time.sleep(0.2)
    if data.get("kind") != "open" or data.get("solution") is not None:
        continue
    if data.get("steps"):
        continue
    lean = data.get("lean") or ""
    if "sorry" in lean or ".answer" in str(data.get("decl") or ""):
        continue
    kept.append({
        "id": pid,
        "decl": data.get("decl"),
        "title": data.get("title"),
        "statement": data.get("statement"),
        "lean": lean,
        "file": data.get("file"),
        "module": data.get("module"),
        "ref": data.get("ref"),
        "difficulty": data.get("difficulty"),
        "score": row["score"],
    })

json.dump(kept, open(CACHE + r"\oeis-shortlist.json", "w", encoding="utf-8"),
          indent=1)
print("kept", len(kept), "of", min(70, len(ranked)), "ranked; detail failures:", len(detail_fail))
for entry in kept[:40]:
    print(f"{entry['score']:3d} {entry['id']:38s} {str(entry['title'])[:48]}")
    print("     " + " ".join(str(entry["lean"]).split())[:180])
