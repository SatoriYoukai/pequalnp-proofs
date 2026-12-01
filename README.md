# Seven-input circuit-size evidence

This collection contains independently replayable results for public units of the [P vs NP project](https://pequalnp.com/). The unit identifiers in the indexes are the original [desk IDs](https://pequalnp.com/desk). The decimal truth tables and netlists are given explicitly so replay can run offline.

| Directory | Result |
| --- | --- |
| [seven-input-census](seven-input-census/) | Exact unrestricted minima and equal-size AND/OR circuits for 166 increasing seven-input tables. The minima are 9 for 45 tables, 10 for 120, and 11 for one. |
| [monotone-upper-witnesses](monotone-upper-witnesses/) | 361 individual AND/OR upper witnesses, with 46,208 input evaluations. This collection includes the 166 first-census IDs and the 53 tight-frontier IDs. |
| [tight-frontier-census](tight-frontier-census/) | 53 additional comparison tables with exact minima and matching AND/OR witnesses. The gate counts and their frequencies are 10 (2), 11 (51). |
| [second-monotone-census](second-monotone-census/) | 126 additional comparison upper witnesses, including one exact minimum of 9 and 20 exact minima of 10. |
| [value-tight-frontier](value-tight-frontier/) | 223 exact results among the 290 value tables with an 11-gate witness. The gate counts and their frequencies are 11 (223). |
| [value-upper-witnesses](value-upper-witnesses/) | 1,964 upper witnesses for the separate exact-value table collection, with 251,392 input evaluations. A total of 290 witnesses use 11 gates. |
| [restriction-library](restriction-library/) | Exact sizes for 110 small-circuit classes, expanded to 7,019 ordered tables. Also includes lower bounds for 1,965 value problems and matching exact certificates for 87 seven-input tables. |
| [formal](formal/) | 26 Lean sources with ACCEPTED checker receipts, exact source hashes, and public provenance links. |
| [formal-methods](formal-methods/) | Local Lean verification of a reusable tight-frontier exclusion lemma and a six-gate root exclusion example. |
| [L-meta-110782](L-meta-110782/) | Exact size 13 by a frontier computation and a matching circuit. Its two first-input restrictions have exact sizes 10 and 12. |
| [L-meta-112317](L-meta-112317/) | Bounds 11 through 13. |
| [accepted-core-lifts](accepted-core-lifts/) | Exact sizes for 60 seven-input tables derived from accepted six-input results. Fifty-three have size 11 and seven have size 12. |
| [cycle-edge-functions](additional-exact-results/cycle-edge-functions/) | Exact monotone sizes 7 and 8 for the 5-cycle and 6-cycle edge functions. |
| [additional-exact-results](additional-exact-results/) | Exact size 11 for L-meta-113496, L-meta-113027 and L-meta-113241. L-meta-113241 also appears in the lift index. |

Across the computational exact-result directories, 541 distinct seven-input tables have matching lower and upper bounds, including 240 comparison census tables. The gate counts and their frequencies are 9 (46), 10 (142), 11 (326), 12 (25), 13 (2). Seven-input totals count each truth table once. The three dedicated upper-witness collections cover 2,451 distinct seven-input tables. The small-circuit library and the two cycle edge functions use fewer inputs.

The census, exclusions and upper witnesses in this collection are research evidence replayed by Python. The first census replay covered 413,305 frontier states and 21,210,822 obligations. The comparison tight-frontier replay covered 285,523 states and 38,497,993 obligations. The value tight-frontier replay covered 1,419,656 states and 183,753,327 obligations. The earlier discussion reports a local Lean check of the 13-gate witness for L-meta-110782. The exact-13 lower bound here uses the supplied computational argument. Official acceptance is established through the project checker. [Discussion #117405](https://github.com/open-goat/pequalnp-proofs/discussions/117405), [research release discussion #120756](https://github.com/open-goat/pequalnp-proofs/discussions/120756)

## Replay

Use Python 3.10 or newer and its standard library. Run from the repository root without Python optimization so verifier assertions remain active. The census, library, and exact-13 frontier checks may take several minutes.

~~~sh
python verify_manifest.py
python seven-input-census/verify.py
python monotone-upper-witnesses/verify.py
python tight-frontier-census/verify.py --index tight-frontier-census/verified-index.csv
python second-monotone-census/replay.py
python value-upper-witnesses/verify.py
python value-tight-frontier/verify.py --index value-tight-frontier/verified-index.csv
python restriction-library/verify.py
python restriction-library/verify.py --library
python L-meta-112317/verify.py
python accepted-core-lifts/verify_lifts.py
python additional-exact-results/verify_cofactors.py
python additional-exact-results/verify_113241.py
python additional-exact-results/cycle-edge-functions/verify_cycles.py
~~~

For the exact-13 check, use the commands in [the result notes](L-meta-110782/README.md). The first census verifier also accepts one or more IDs as arguments for a smaller replay. The restriction library README explains how to regenerate its lower-bound census.

A truth table integer stores the value for row r at bit r. Within a row, input i is bit i. AND and OR use two operands, and NOT uses one. A netlist lists gates in topological order after its inputs, starting at wire 7 for seven-input tables. Each gate costs one, and fanout is unrestricted.

The public problem statements and tables are credited to [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs). The evidence, verifier code, and documentation are distributed under the [Apache License 2.0](LICENSE).
