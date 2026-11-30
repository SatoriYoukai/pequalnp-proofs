# Exact census

Each row of [index.csv](index.csv) gives the original desk ID, the exact unrestricted minimum, the number of certified frontier states, the number of sampled rows used for the lower bound, and the full decimal truth table. Each compressed record supplies an AND/OR witness and a lower-bound certificate. The verifier checks the witness on all 128 rows, including for the records that use a strict subset of rows for the lower bound.

For an upper witness of size m, the lower-bound certificate excludes all circuits of at most m−1 gates on its recorded sample. A circuit that evaluates the whole table must agree on that sample. A smallest circuit matching the sample can remove dead gates, propagate constants and reuse any earlier wire with an identical sample signature. On each cut of a topological order, record the distinct sample signatures of the live wires. Any gate transition makes a new signature and retires each operand if its last use was at that gate. The verifier considers subsets of initial inputs and checks closure under every feasible successor.

For a frontier of width w with s gates left, w ≤ s+1 is necessary because a binary gate can decrease width by at most one. Each positive and negative row must differ on at least one frontier wire. At w=s+1 every gate in the completion must retire both operands, so the completion is monotone in the frontier and each opposite-label row pair must have a wire on which the positive row is 1 and the negative row is 0. These are necessary conditions only. The certificate proves exclusion by covering all successors that pass them, while excluding the singleton target.

An AND/OR witness of size m together with the unrestricted lower bound proves that NOT gates cannot reduce the optimum for that table. Run the verifier with an ID for a single result.

~~~sh
python seven-input-census/verify.py L-meta-114425
~~~
