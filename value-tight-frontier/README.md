# Exact values from tight frontier closure

These records are for the value-unit collection. The independently replayed certificates match full-table AND/OR witnesses with an exclusion of every smaller AND/OR/NOT circuit. The 290-target sweep began with an 11-gate circuit for each table. This archive contains its completed exact certificates. The [index](verified-index.csv) names the source units, exact counts, sample rows, enumerated states, replay obligations and archive digests. See the [frontier argument](../tight-frontier-census/README.md) for the verifier rules.

At this snapshot, 223 of the 290 targets have independently replayed exact 11-gate results. Twenty-six searches reached a resource limit or stopped with a worker error. The other 41 were pending or stopped at the cutoff. Those 67 targets retain their checked upper witnesses.

Run from the repository root with Python 3.10 or newer.

~~~sh
python value-tight-frontier/verify.py --index value-tight-frontier/verified-index.csv
~~~
