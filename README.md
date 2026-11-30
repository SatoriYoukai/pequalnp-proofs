# Seven-input circuit-size evidence

This collection contains independently replayable results for public units of the [P vs NP project](https://pequalnp.com/). The unit identifiers in the indexes are the original [desk IDs](https://pequalnp.com/desk). The decimal truth tables and netlists are given explicitly so replay can run offline.

| Directory | Result |
| --- | --- |
| [seven-input-census](seven-input-census/) | Exact unrestricted minima and equal-size AND/OR circuits for 166 increasing seven-input tables. The minima are 9 for 45 tables, 10 for 120, and 11 for one. |
| [monotone-upper-witnesses](monotone-upper-witnesses/) | 361 individual AND/OR upper witnesses, with 46,208 input evaluations. This collection includes the 166 census IDs. |
| [L-meta-110782](L-meta-110782/) | Exact size 13 by a frontier computation and a matching circuit. Its two first-input restrictions have exact sizes 10 and 12. |
| [L-meta-112317](L-meta-112317/) | Bounds 11 through 13. |
| [accepted-core-lifts](accepted-core-lifts/) | Exact sizes for 21 seven-input tables derived from accepted six-input results. Nineteen have size 11 and two have size 12. |
| [additional-exact-results](additional-exact-results/) | Exact size 11 for L-meta-113496, L-meta-113027 and L-meta-113241. L-meta-113241 also appears in the lift index. |

The census, exclusions and upper witnesses in this collection are research evidence replayed by Python. The census verification covered 413,305 frontier states and 21,210,822 successor and initial-state obligations. The earlier discussion reports a local Lean check of the 13-gate witness for L-meta-110782. The exact-13 lower bound here uses the supplied computational argument. Official acceptance is established through the project checker. [Discussion #117405](https://github.com/open-goat/pequalnp-proofs/discussions/117405)

## Replay

Use Python 3.10 or newer and its standard library. Run from the repository root without Python optimization so verifier assertions remain active. The census and exact-13 frontier checks may take several minutes.

~~~sh
python verify_manifest.py
python seven-input-census/verify.py
python monotone-upper-witnesses/verify.py
python L-meta-112317/verify.py
python accepted-core-lifts/verify_lifts.py
python additional-exact-results/verify_cofactors.py
python additional-exact-results/verify_113241.py
~~~

For the exact-13 check, use the commands in [the result notes](L-meta-110782/README.md). The census verifier also accepts one or more IDs as arguments for a smaller replay.

A truth table integer stores the value for row r at bit r. Within a row, input i is bit i. AND and OR use two operands, and NOT uses one. A netlist lists gates in topological order after its inputs, starting at wire 7 for seven-input tables. Each gate costs one, and fanout is unrestricted.

The public problem statements and tables are credited to [open-goat/pequalnp-proofs](https://github.com/open-goat/pequalnp-proofs). The evidence, verifier code, and documentation are distributed under the [Apache License 2.0](LICENSE).
