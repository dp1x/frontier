from itertools import combinations

def pg_lines(d):
    pts = list(range(1, 2**d))
    lines = set()
    for a, b in combinations(pts, 2):
        c = a ^ b
        if c:
            lines.add(tuple(sorted((a, b, c))))
    return pts, sorted(lines)

for d in (2, 3, 4):
    pts, lines = pg_lines(d)
    pairs = {}
    for line in lines:
        for x, y in combinations(line, 2):
            pairs[(x, y)] = pairs.get((x, y), 0) + 1
    sts = len(pairs) == len(pts) * (len(pts) - 1) // 2 and all(v == 1 for v in pairs.values())
    union = set().union(*map(set, lines))
    print(f"PG({d},2): points={len(pts)} lines={len(lines)} STS={sts} union={len(union)}")

# Fano plane on {1..7}, XOR labelling: the four lines of a triangle
four = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
union4 = set().union(*map(set, four))
print(f"Fano 4 lines {four}: union={sorted(union4)} size={len(union4)}; need >= {len(four)+3}: {len(union4) >= len(four)+3}")
