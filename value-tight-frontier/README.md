# Exact values from tight frontier closure

These records are for the value-unit collection. The independently replayed certificates match full-table AND/OR witnesses with an exclusion of every smaller AND/OR/NOT circuit. The [index](verified-index.csv) names the source units, exact counts, sample rows, enumerated states, replay obligations and archive digests. See the [frontier argument](../tight-frontier-census/README.md) for the verifier rules.

Run from the repository root with Python 3.10 or newer.

~~~sh
python value-tight-frontier/verify.py --index value-tight-frontier/verified-index.csv
~~~
