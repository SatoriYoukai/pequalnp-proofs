"""Independent verifier for the restriction proofs and small exact classes."""
import argparse
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent

def mask(n):
    return (1<<(1<<n))-1

def columns(n):
    return [sum(((r>>i)&1)<<r for r in range(1<<n)) for i in range(n)]

def cut(n,table,i,fixed):
    out=0
    bit=1<<i
    for row in range(1<<(n-1)):
        before=row&(bit-1)
        after=row^before
        out|=((table>>(before | (after<<1) | (fixed<<i)))&1)<<row
    return out

def check_witness(n,target,gates,output):
    for row in range(1<<n):
        w=[(row>>i)&1 for i in range(n)]
        for op,left,*rest in gates:
            assert 0<=left<len(w)
            if op=="not":
                assert not rest
                value=1-w[left]
            else:
                right,=rest
                assert 0<=right<len(w) and op in ("and","or")
                value=(w[left]&w[right]) if op=="and" else (w[left]|w[right])
            w.append(value)
        assert 0<=output<len(w) and w[output]==((target>>row)&1)

@lru_cache(maxsize=300)
def exclude(n,target,limit):
    """Layer-by-layer closure, independently of the library DFS implementation."""
    w=tuple(sorted(columns(n)))
    assert all(cut(n,target,i,0)!=cut(n,target,i,1) for i in range(n))
    if limit<n-1:
        return 0
    expected=1<<n
    correct=[r for r in range(expected) if target>>r&1]
    wrong=[r for r in range(expected) if not target>>r&1]
    total_pairs=len(correct)*len(wrong)
    all_pairs=(1<<total_pairs)-1
    full=mask(n)
    @lru_cache(maxsize=8192)
    def pair_flags(value):
        differences=positive=0
        for i,one in enumerate(correct):
            for j,zero in enumerate(wrong):
                one_value=value>>one&1
                zero_value=value>>zero&1
                token=1<<(i*len(wrong)+j)
                if one_value != zero_value:
                    differences|=token
                    if one_value:
                        positive|=token
        return positive,differences
    def worth(state, remaining):
        if len(state)>remaining+1:
            return False
        directed=len(state)==remaining+1
        hit=0
        for val in state:
            pair=pair_flags(val)
            hit|=pair[0 if directed else 1]
        return hit==all_pairs
    current={w}
    count=0
    for remaining in range(limit,0,-1):
        following=set()
        for state in current:
            assert state!=(target,)
            count+=1
            old=set(state)
            possibilities=[(full^a,(a,)) for a in state]
            for a,b in combinations(state,2):
                possibilities.extend(((a&b,(a,b)),(a|b,(a,b))))
            for value,operands in possibilities:
                if value in old or value in (0,full):
                    continue
                fixed=(old-set(operands))|{value}
                for bits in range(1<<len(operands)):
                    nxt=fixed|{a for k,a in enumerate(operands) if bits>>k&1}
                    assert nxt!={target},(n,target,limit)
                    if remaining>1 and worth(nxt,remaining-1):
                        following.add(tuple(sorted(nxt)))
            assert len(following)<=220_000,(n,target,limit)
        current=following
    assert not current
    return count

def check_proof(n,table,bound,proof):
    rule,*args=proof
    if rule=="trivial":
        assert bound==0 and not args
        return 0
    if rule=="essential":
        assert not args and bound<=n-1
        assert all(cut(n,table,i,0)!=cut(n,table,i,1) for i in range(n))
        return 0
    if rule=="negative":
        assert not args and n==1 and table==1 and bound==1
        return 0
    if rule=="frontier":
        assert not args and n<=5
        return exclude(n,table,bound-1)
    i,*extra=args
    assert 0<=i<n
    a,b=cut(n,table,i,0),cut(n,table,i,1)
    if rule=="irrelevant":
        subtree,=extra
        assert a==b
        return check_proof(n-1,a,bound,subtree)
    if rule=="one":
        fixed,subtree=extra
        assert fixed in (0,1) and a!=b and bound>=1
        return check_proof(n-1,(a,b)[fixed],bound-1,subtree)
    assert rule=="two"
    left,right=extra
    assert a!=b and a not in (0,mask(n-1)) and b not in (0,mask(n-1)) and bound>=2
    return check_proof(n-1,a,bound-2,left)+check_proof(n-1,b,bound-2,right)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("filename",type=Path,nargs="?",default=HERE/"matched.json")
    p.add_argument("--library",action="store_true")
    p.add_argument("--skip-library-lower",action="store_true")
    args=p.parse_args()
    seen=set()
    if args.library or args.skip_library_lower:
        rows=json.loads((HERE/"small-classes.json").read_text())
        for r in rows:
            n,f,k=r["n"],r["table"],r["lower"]
            assert (n,f) not in seen
            seen.add((n,f))
            gates,output=r["witness"]
            assert len(gates)==k
            check_witness(n,f,gates,output)
            if not args.skip_library_lower:
                print("LIBRARY",n,f,k,exclude(n,f,k-1),flush=True)
        from library import classes
        orbit_sizes = {(r["n"],r["table"]):r["lower"] for r in rows}
        orbit_rows = {(n,f,orbit_sizes[n,g],True) for n in range(2,6) for g,orbit in classes(n) for f in orbit}
        saved_rows = {tuple(row) for row in json.loads((HERE/"small-library.json").read_text())}
        assert orbit_rows==saved_rows
        assert len(orbit_rows)==len(json.loads((HERE/"small-library.json").read_text()))
        print("LIBRARY WITNESSES",len(seen),"ORDERED TABLES",len(orbit_rows),flush=True)
    else:
        for r in json.loads(args.filename.read_text()):
            id,n,f,k=r["id"],r["n"],r["table"],r["size"]
            assert id not in seen and len(r["gates"])==k
            seen.add(id)
            check_witness(n,f,r["gates"],r["output"])
            print(id,n,k,"frontier states",check_proof(n,f,k,r["proof"]),flush=True)
        print("VERIFIED",len(seen),flush=True)

if __name__=="__main__":
    main()
