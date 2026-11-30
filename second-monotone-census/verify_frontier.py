"""Find a small family of sample pairs that closes a recorded frontier graph."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
import gzip
import json
from pathlib import Path


def verify(record, pairs_limit=0):
    rows = record["rows"]
    table = int(record["table"])
    full = (1 << len(rows)) - 1
    target = sum((table >> r & 1) << i for i, r in enumerate(rows))
    good = [i for i in range(len(rows)) if target >> i & 1]
    bad = [i for i in range(len(rows)) if not target >> i & 1]
    pairs = sorted(((n, p) for p in good for n in bad),
                   key=lambda pair: ((rows[pair[0]] ^ rows[pair[1]]).bit_count(), pair))
    if pairs_limit:
        pairs = pairs[:pairs_limit]
    search_mask = (1 << len(pairs)) - 1
    root = [sum((r >> v & 1) << i for i, r in enumerate(rows)) for v in range(7)]
    buckets = [set(map(tuple, group)) for group in record["states"]]
    assert [len(g) for g in buckets] == [len(g) for g in record["states"]]
    assert all(len(g) == 0 for g in buckets[:1])

    positive_bits = [[] for i in rows]
    negative_bits = [[] for i in rows]
    for i, (n, p) in enumerate(pairs):
        positive_bits[p].append(1 << i)
        negative_bits[n].append(1 << i)
    positive_masks = [sum(bits) for bits in positive_bits]
    negative_masks = [sum(bits) for bits in negative_bits]

    @cache
    def masks(value):
        left = right = 0
        for i in good:
            if value >> i & 1:
                right |= positive_masks[i]
        for i in bad:
            if value >> i & 1:
                left |= negative_masks[i]
        return right & ~left, right ^ left

    selected = 0
    misses = set()

    def need_pair(s, state):
        if state in buckets[s] or len(state) > s + 1:
            return
        assert state != (target,), (s, state)
        mode = int(len(state) != s + 1)
        cover = 0
        for value in state:
            cover |= masks(value)[mode]
        missing = search_mask ^ cover
        assert missing, (s, state, "unaccounted live frontier")
        if missing & selected == 0:
            misses.add(missing)

    for s, group in enumerate(buckets):
        for sub in range(128):
            need_pair(s, tuple(sorted(root[i] for i in range(7) if sub >> i & 1)))
        for state in group:
            assert state and 0 < len(state) <= s + 1 and state != (target,)
            assert state == tuple(sorted(set(state))) and all(0 < w < full for w in state)
            slack = s + 1 - len(state)
            for nchosen in (1, 2):
                for operands in combinations(state, nchosen):
                    if nchosen == 1:
                        if slack == 0:
                            continue
                        values = (full ^ operands[0],)
                    else:
                        a, b = operands
                        values = (a & b, a | b)
                    for value in values:
                        if not 0 < value < full or value in state:
                            continue
                        survivors = tuple(w for w in state if w not in operands) + (value,)
                        room = min(nchosen, slack - int(nchosen == 1))
                        for preserve in range(room + 1):
                            for kept in combinations(operands, preserve):
                                need_pair(s - 1, tuple(sorted(survivors + kept)))
    if not misses:
        return []
    # Pick forced pairs, and greedily cover remaining constraints. Bit positions
    # already prioritize pairs differing in fewer input coordinates.
    forced = 0
    for choice in misses:
        if choice.bit_count() == 1:
            forced |= choice
    selected |= forced
    misses = {choice for choice in misses if not (choice & selected)}
    while misses:
        frequency = Counter()
        for choice in misses:
            # Counting the nearest eight candidates controls the cost on dense tables.
            for _ in range(min(8, choice.bit_count())):
                least = choice & -choice
                frequency[least] += 1
                choice ^= least
        best = max(frequency, key=lambda bit: (frequency[bit], -bit))
        misses = {choice for choice in misses if not choice & best}
        selected |= best
    return [pair for i, pair in enumerate(pairs) if selected >> i & 1]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("graphs", type=Path, nargs="+")
    args = p.parse_args()
    for path in args.graphs:
        with gzip.open(path, "rt", encoding="ascii") as stream:
            record = json.load(stream)
        pairs = verify(record)
        sample = sorted({record["rows"][i] for pair in pairs for i in pair})
        print(json.dumps({"id": record["id"], "pairs": pairs, "rows": sample,
                          "count": len(pairs), "row_count": len(sample)}), flush=True)


if __name__ == "__main__":
    main()
