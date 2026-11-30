"""Verify the claimed witness and completed 10-gate frontier independently."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
DATA = ROOT
TARGET = 340282366920938463371140885898411900928

def replay(witness, target, n):
    data = json.loads(witness.read_text())
    gates = data["gates"]
    output = data["output"]
    assert data["size"] == len(gates)
    for row in range(1 << n):
        values = [(row >> i) & 1 for i in range(n)]
        for op, a, *rest in gates:
            assert 0 <= a < len(values)
            if op == "not":
                assert not rest
                values.append(1-values[a])
            else:
                b, = rest
                assert 0 <= b < len(values)
                assert op in ("and", "or")
                values.append(values[a] & values[b] if op == "and" else values[a] | values[b])
        assert values[output] == ((target >> row) & 1), row
    print("WITNESS VERIFIED", n, len(gates), 1 << n, witness.name, flush=True)

def verify_closure():
    rows = json.loads((DATA / "rows.json").read_text())
    assert len(rows) == 48 and rows == sorted(set(rows))
    assert 0 <= rows[0] and rows[-1] < 128
    positive = [i for i,r in enumerate(rows) if TARGET >> r & 1]
    negative = [i for i,r in enumerate(rows) if not TARGET >> r & 1]
    pair_count = len(positive) * len(negative)
    pair_mask = (1 << pair_count) - 1
    row_mask = (1 << len(rows)) - 1
    label = {r:(TARGET >> r)&1 for r in rows}
    inputs = tuple(sorted(sum(((r>>i)&1)<<j for j,r in enumerate(rows)) for i in range(7)))
    target = sum(1<<i for i in positive)
    assert all(any(not r & (1<<i) and label.get(r^(1<<i), value) != value for r,value in label.items()) for i in range(7))

    @lru_cache(maxsize=None)
    def cover(w):
        direct = reverse = 0
        for j,p in enumerate(positive):
            for k,q in enumerate(negative):
                first, second = (w>>p)&1, (w>>q)&1
                if first > second:
                    direct |= 1 << (j*len(negative)+k)
                elif first < second:
                    reverse |= 1 << (j*len(negative)+k)
        return direct, direct | reverse

    buckets = [set(map(tuple, inner)) for inner in json.loads((DATA/"112317-k10-round2-48rows.json").read_text())]
    assert inputs in buckets[10]
    assert not buckets[0]
    edges = 0
    for left in range(10, 0, -1):
        for state in buckets[left]:
            assert state == tuple(sorted(set(state))) and state != (target,) and len(state) <= left+1
            wire_set = frozenset(state)
            gates = [(row_mask ^ a, (a,)) for a in state]
            for a,b in combinations(state,2):
                gates.extend([(a & b,(a,b)),(a | b,(a,b))])
            for output,operands in gates:
                if output in wire_set or output in (0,row_mask):
                    continue
                for dropped in range(1<<len(operands)):
                    new = (wire_set - {o for i,o in enumerate(operands) if dropped>>i&1}) | {output}
                    assert new != {target}
                    if left==1 or len(new)>left:
                        continue
                    mode = int(len(new) != left)
                    seen = 0
                    for w in new:
                        seen |= cover(w)[mode]
                    if seen == pair_mask:
                        assert tuple(sorted(new)) in buckets[left-1], (left,state,output,operands,dropped)
                    edges += 1
        print("CLOSED LAYER", left, len(buckets[left]), edges, flush=True)
    print("CLOSURE VERIFIED", sum(map(len,buckets)), edges, flush=True)

if __name__ == "__main__":
    replay(DATA/"112317-upper.json", TARGET, 7)
    replay(ROOT/"112317-upper-alt.json", TARGET, 7)
    cofactor = sum(((TARGET>>((r&3)|((r>>2)<<3)))&1)<<r for r in range(64))
    replay(ROOT/"x2-zero-upper11.json", cofactor, 6)
    verify_closure()
