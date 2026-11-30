"""Verify all 128 Boolean rows of each seven-input gate-list witness."""
import json
from pathlib import Path
import re
import sys

ALLOWED = {'id', 'table', 'upper', 'polarity', 'out', 'gates'}

def verify(row):
    assert row.keys()==ALLOWED
    assert re.fullmatch(r'L-meta-[0-9]+',row['id'])
    f=int(row['table'])
    assert str(f)==row['table'] and 0<f<(1<<128)-1
    gates=row['gates']
    assert len(gates)==row['upper'] and 0<=row['out']<7+len(gates)
    neg=sum(g[0]=='not' for g in gates)
    assert (row['polarity'],neg) in {('increasing',0),('decreasing',1)}
    if neg:
        assert row['out']==len(gates)+6 and gates[-1][0]=='not'
    for n,(op,*args) in enumerate(gates,7):
        assert op in ('not','and','or') and len(args)==(1 if op=='not' else 2)
        assert all(type(j) is int and 0<=j<n for j in args)
    needed={row['out']}
    for n in range(len(gates)+6,6,-1):
        assert n in needed,(row['id'],'unused gate',n)
        needed.update(gates[n-7][1:])
    for r in range(128):
        values=[bool(r>>i&1) for i in range(7)]
        for op,a,*args in gates:
            if op=='not':
                values.append(not values[a])
            else:
                b=args[0]
                values.append(values[a] and values[b] if op=='and' else values[a] or values[b])
        assert values[row['out']]==bool((f>>r)&1),(row['id'],r)

def main():
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name('witnesses.jsonl')
    seen_ids, seen_tables = set(), set()
    histogram = {}
    with source.open(encoding='utf-8') as stream:
        for line in stream:
            row = json.loads(line)
            verify(row)
            assert row['id'] not in seen_ids and row['table'] not in seen_tables
            seen_ids.add(row['id'])
            seen_tables.add(row['table'])
            upper = row['upper']
            histogram[upper] = 1 + histogram.get(upper, 0)
    assert len(seen_ids) == 1964
    print('Verified', len(seen_ids), 'circuits on', len(seen_ids) * 128, 'Boolean assignments.')
    print('Gate counts:', dict(sorted(histogram.items())))

if __name__ == '__main__':
    main()
