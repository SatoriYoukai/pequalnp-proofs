"""Exact monotone 4/5-input classes by exhaustive arbitrary-gate frontier."""
import argparse
from functools import lru_cache
from itertools import combinations, permutations
import json
from pathlib import Path
from time import process_time

from restrict import HERE, MASK, X, cof

@lru_cache(None)
def tables(n):
    if n == 0:
        return (0,1)
    small = tables(n-1)
    return tuple(a | (b << (1 << (n-1))) for a in small for b in small if a & b == a)

def dual(n, f):
    return MASK[n] ^ sum((f >> r & 1) << ((1 << n)-1-r) for r in range(1<<n))

def classes(n):
    orderings = tuple(tuple(sum((r>>i&1)<<j for j,i in enumerate(p))
                            for r in range(1<<n)) for p in permutations(range(n)))
    todo = {f for f in tables(n) if all(a != b for a,b in (cof(n,f,i) for i in range(n)))}
    while todo:
        f = min(todo)
        orbit = set()
        for g in (f, dual(n,f)):
            ones = tuple(r for r in range(1<<n) if g>>r&1)
            for permutation in orderings:
                orbit.add(sum(1 << permutation[r] for r in ones))
        assert f in orbit and orbit <= todo
        todo.difference_update(orbit)
        yield f, sorted(orbit)

def explore(n, target, limit, cap):
    """Return an exact witness, an exhausted frontier, or a capped search."""
    full = MASK[n]
    pos = tuple(r for r in range(1<<n) if target>>r&1)
    neg = tuple(r for r in range(1<<n) if not target>>r&1)
    pairs = (1<<(len(pos)*len(neg)))-1
    neg_mask = (1<<len(neg))-1

    @lru_cache(maxsize=4096)
    def cover(wire):
        negative_high = sum((wire>>r&1)<<i for i,r in enumerate(neg))
        negative_low = negative_high ^ neg_mask
        d = u = 0
        for i,r in enumerate(pos):
            if wire >> r & 1:
                d |= negative_low << (i*len(neg))
            else:
                u |= negative_high << (i*len(neg))
        return d,u|d

    memo = [set() for j in range(limit+1)]
    states = 0
    moves = []
    class Cap(Exception):
        pass

    def visit(left, live):
        nonlocal states
        if live == (target,):
            return True
        slack = left+1-len(live)
        if left == 0 or slack < 0 or live in memo[left]:
            return False
        mode = int(bool(slack))
        combined = 0
        for w in live:
            combined |= cover(w)[mode]
        if combined != pairs:
            return False
        states += 1
        if states > cap:
            raise Cap
        memo[left].add(live)
        occupied = set(live)
        for a,b in combinations(live,2):
            rest = occupied-{a,b}
            keep = ((), (a,), (b,), (a,b)) if slack>=2 else ((), (a,), (b,)) if slack else ((),)
            for op, v in (("and", a&b), ("or", a|b)):
                if v not in occupied and v not in (0,full):
                    for k in keep:
                        moves.append((op,a,b,v))
                        if visit(left-1,tuple(sorted(rest.union((v,),k)))):
                            return True
                        moves.pop()
        if slack:
            for a in live:
                v = full ^ a
                if v not in occupied and v not in (0,full):
                    moves.append(("not",a,-1,v))
                    if visit(left-1,tuple(sorted((occupied-{a})|{v}))):
                        return True
                    if slack>=2 and visit(left-1,tuple(sorted(occupied|{v}))):
                        return True
                    moves.pop()
        return False

    try:
        found = visit(limit,tuple(sorted(X[n])))
    except Cap:
        return "cap", states, None
    if not found:
        return "exhausted", states, None
    wires = {value:i for i,value in enumerate(X[n])}
    gates = []
    for op,a,b,v in moves:
        gates.append((op,wires[a]) if op=="not" else (op,wires[a],wires[b]))
        wires[v] = n+len(gates)-1
    return "witness", states, [gates,wires[target]]

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cap", type=int, default=75_000)
    parser.add_argument("--max", type=int, default=10)
    args = parser.parse_args()
    rows = []
    reps = []
    for n in range(2,6):
        for f, orbit in classes(n):
            t = process_time()
            lower = n-1
            trace = []
            witness = None
            for k in range(lower,args.max+1):
                status, count, witness = explore(n,f,k,max(args.cap,200_000) if (n,f)==(5,3900735488) else args.cap)
                trace.append((k,status,count))
                if status != "exhausted":
                    break
                lower = k+1
            print(n, f, len(orbit), lower, trace, round(process_time()-t,2), flush=True)
            reps.append(dict(n=n,table=f,lower=lower,trace=trace,witness=witness))
            rows.extend((n,g,lower,witness is not None) for g in orbit)
            (HERE/"small-library.json").write_text(json.dumps(rows,separators=(",",":")))
            (HERE/"small-classes.json").write_text(json.dumps(reps,separators=(",",":")))

if __name__ == "__main__":
    main()
