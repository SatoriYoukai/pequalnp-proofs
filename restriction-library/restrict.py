"""Gate-elimination lower bounds for the desk value snapshot."""
import argparse
import collections
import json
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
MASK = tuple((1 << (1 << n))-1 for n in range(8))
X = tuple(tuple(sum(((r >> i) & 1) << r for r in range(1 << n)) for i in range(n)) for n in range(8))
def cof(n, table, i):
    step = 1 << i
    block = (1 << step) - 1
    low = high = 0
    for j in range(0, 1 << (n-1), step):
        low |= ((table >> (2*j)) & block) << j
        high |= ((table >> (2*j+step)) & block) << j
    return low, high


def increasing(n, table):
    return not any(((table & (MASK[n] ^ wire)) << (1 << i)) & ~table for i, wire in enumerate(X[n]))


def build_lower(exact):
    @lru_cache(maxsize=120_000)
    def lower(n, table):
        if not table or table == MASK[n]:
            return 0
        if n == 1:
            return int(table == 1)
        cuts = [cof(n, table, i) for i in range(n)]
        for a, b in cuts:
            if a == b:
                return lower(n-1,a)
        bound = n-1
        if n <= 5 and increasing(n, table):
            bound = max(bound, exact.get((n, table), 0))
        for a, b in cuts:
            l, r = lower(n-1,a), lower(n-1,b)
            bound = max(bound, 1+max(l,r))
            if a not in (0,MASK[n-1]) and b not in (0,MASK[n-1]):
                bound = max(bound, 2+min(l,r))
        return bound
    return lower


def read_library():
    rows = json.loads((HERE/"small-library.json").read_text())
    return {(n, table): lower for n, table, lower, _ in rows}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input", type=Path, default=HERE/"census-input.json")
    parser.add_argument("--out", type=Path, default=HERE/"bounds-replay.json")
    args = parser.parse_args()
    lower = build_lower(read_library())
    rows = []
    for row in json.loads(args.input.read_text()):
        row["lower"] = lower(row["n"],row["table"])
        rows.append(row)
    args.out.write_text(json.dumps(rows, separators=(",",":"))+chr(10))
    print(len(rows), sorted(collections.Counter(row["lower"] for row in rows).items()), lower.cache_info())

if __name__ == "__main__":
    main()
