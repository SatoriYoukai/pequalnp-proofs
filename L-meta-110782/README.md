# L-meta-110782 exact size 13

In the ruling's AND/OR/NOT model with fan-in at most two and all gates counted, the seven-input table 340277170583424297608986083653184389120 has circuit complexity **13**. Its x0=0 and x0=1 restrictions have complexity **10** and **12**, respectively. The lower bounds combine the argument below with a full-table frontier replay. The frontier replay runs in Python. A Lean formalization of the lower bound remains open.

## Tables and witnesses

Row r assigns bit i of r to input xi. Bit r of the truth table integer is the answer on row r. After removing x0, the cofactors read bits 2r and 2r+1 of the seven-input table. This gives 18373274708889042944 and 18445332302926970880. The two differ exactly at row 56, where the first is false and the second is true.

Starting from wires 0 through n−1, each pair below appends a wire. A is AND and O is OR. The final wire is the output.

- x0=0, six inputs, ten gates: A(0,4) A(6,2) O(7,5) O(6,2) A(1,3) A(10,8) A(9,5) O(11,12) O(3,4) A(13,14).
- x0=1, six inputs, twelve gates: O(1,2) A(3,6) O(0,2) A(4,8) O(7,9) A(3,4) O(10,11) A(5,12) A(0,1) A(2,14) A(11,15) O(13,16).
- Original, seven inputs, thirteen gates: O(2,3) A(4,7) O(1,3) A(5,9) O(8,10) A(4,5) A(0,12) O(11,13) A(6,14) A(1,2) A(3,16) A(12,17) O(15,18).

## Restricting the posted circuit model

Fix the input length and process the original gates in order. Interpret each original operand by its old wire index before rebuilding the circuit. An index beyond the prefix available at that gate denotes false. For AND and OR the empty list yields true and false respectively, and a singleton gives an alias. NOT reads the first operand with false as its default and ignores the rest. Treat constants and aliases as rewrites during rebuilding. Constant propagation folds every gate with a constant argument or forwards its remaining nonconstant input, so for a nonconstant output the rebuilt output refers to an actual input or gate. This also handles repeated operands, original output indices within the gate list, and dead suffix gates.

The original table depends on x0, and its output is no projection. There is at least one gate in its semantic output cone reading x0. Fixing x0=1 simplifies such a gate to a constant or an alias without adding gates. A circuit of size at most 12 would therefore give an x0=1 cofactor circuit of size at most 11.

For the frontier argument, work with a smallest circuit for the relevant six-input cofactor. Remove dead gates. Propagate constants and replace every gate that duplicates the full truth table of any earlier input or gate with a reference to that earlier wire. Thus each produced value is nonconstant and new, and every binary gate has two distinct operands. The six inputs are all essential.

## Exhaustive frontier search

At each topological cut keep exactly those available wires with a later consumer, with a terminal convention that retains the output at the final cut. Store their full 64-bit tables as a sorted tuple. The initial frontier holds the six input tables. A transition applies NOT, AND or OR to available operands and either retains each operand or retires it. It leaves unrelated wires untouched. Retire operands at their last uses to realize any smallest circuit as a search path. Since evaluation and all tests depend only on the tuple and remaining budget, identical tuples in one layer have identical future options.

Let m be the frontier width and s the remaining gate budget. These necessary tests preserve any path with a completion within budget.

1. Require m ≤ s+1 because every gate reduces width by at most one and the final width is one.
2. For every pair (p,n) of a positive row and a negative row, require at least one frontier wire that differs on p and n. Equal frontier values stay equal under future gates.
3. At m=s+1, every remaining gate is binary and retires both operands. The continuation is a monotone read-once formula over the frontier. Each (p,n) requires a wire with value 1 at p and value 0 at n. The standard deterministic formula protocol routes (p,n) down a true child at OR using p, and down a false child at AND using n. The region reaching each leaf is a rectangle: along its fixed path, the OR choices constrain only p and the AND choices constrain only n. A pair with a unique forward-separating wire must reach its leaf. The Cartesian hulls of these forced regions must be disjoint across wires, since leaf regions are disjoint. Reject intersections.
4. At m=s, any completion with a NOT has exactly one NOT and no binary gate that retains an operand. The NOT retires its operand. Otherwise the maximum achievable decrease is below m−1. The formula with one NOT becomes monotone with a fixed polarity for each frontier wire by De Morgan. If forward separation fails using all positive polarities, test whether some polarity assignment lets the frontier separate all (p,n) in the forward direction. Every monotone or one-NOT completion passes this test.

The search checks for a singleton output after every transition, so smaller circuits within the starting budget are covered without padding. The 11-gate x0=1 search retained 332,260 states and recorded 38,044,818 candidate attempts without reaching the target. The 9-gate x0=0 search retained 1,790 states and recorded 187,421 candidate attempts, also without reaching the target. These counters include a starting count of one. The independently evaluated witnesses meet the resulting lower bounds.

## Replay

Place the Python frontier script alongside the witness script and run with Python 3. The frontier script is the original full-table search, with line endings normalized for this release. Its explicit performance limits abort with an exception if exceeded.

```sh
python witnesses.py
python frontier-k11.py
python -c "import runpy; r=runpy.run_path('frontier-k11.py'); assert r['run'](0, tuple(range(64)), 9) == (1790, 187421)"
```

For x0=1 the numbers of states by increasing remaining gate budget, starting at zero, are [0, 0, 0, 9, 310, 5733, 106060, 173853, 44513, 1737, 44, 1]. For x0=0 they are [0, 0, 0, 0, 16, 96, 866, 767, 44, 1].
