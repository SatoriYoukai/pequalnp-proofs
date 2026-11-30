# Forced rectangles in tight circuit frontiers

This directory contains seven-input circuit certificates. Each accepted record proves that the unrestricted fan-in-at-most-two AND/OR/NOT minimum is the length of the bundled AND/OR witness. The checker evaluates the witness on all 128 input rows and checks the lower bound by finite closure.

Run the independent standard-library checker with Python 3.10 or newer, passing one or more record paths.

```text
python verify.py L-meta-114458.json.gz L-meta-114586.json.gz L-meta-114906.json.gz
```

To replay a published tranche, use `python verify.py --index verified-index.csv`. The checker also compares the compressed archive digests and the index totals in this mode. Place the archives alongside the index or under its `data` directory.

A record contains the exact table as a decimal string, the row list, the gate list, the output index, the survivor buckets indexed by remaining gate budget, and a pruning version. Wire indices 0 through 6 refer to inputs. Gate number j appends wire 7+j. Row r assigns bit i of r to input i. Its label is bit r of the table.

## Normalization

A full witness would also agree with a sample if one is used. Minimize over circuits agreeing on the listed rows. Rebuild in the order of the original gate list using an old-to-new wire map. At each step interpret an operand beyond the old prefix as false. Empty AND and OR evaluate to true and false respectively, singleton AND and OR forward the operand, and NOT reads its first operand or false if absent. Extra NOT operands do not affect the result. Propagate constants, forward repeated binary operands, and replace a gate by an earlier wire whenever their masks agree on these rows. The original output index is interpreted the same way. Since the sampled target is nonconstant, its output points to a nonconstant wire. Drop gates outside its cone. No primary input or gate is duplicated by these operations, and they cannot increase gate count.

The live frontier of the normalized output cone comprises the currently available wires with later consumers and finally the singleton output. At each gate, keep each operand exactly if it has remaining uses. An AND or OR can retire zero, one, or two operands. NOT can retire zero or one. Unrelated live wires remain. Sort the masks to identify states having the same future choices. Reject a state when its width exceeds the remaining budget plus one, because one gate reduces width by at most one. Reject if any positive/negative sample pair agrees on every wire, because agreement on the entire frontier persists.

## Tight budget and forced rectangles

Suppose m wires are live and the remaining budget s satisfies m=s+1. Every gate must be binary and retire both operands to reach width one. Thus the continuation is a monotone read-once formula over the live wires. For every positive row p and negative row n, the formula must separate (p,n) using some wire with value 1 on p and 0 on n.

For a fixed such formula, choose the leftmost true child at every OR using p, and the leftmost false child at every AND using n. The pair keeps value 1 at p and 0 at n down this path. A pair with exactly one forward-separating wire is forced to the leaf for that wire. The pairs that route to any leaf form a rectangle. The fixed path constrains p only at OR decisions and n only at AND decisions. Therefore the Cartesian hull of all pairs forced to one leaf lies within that leaf's region. Distinct leaves have disjoint regions, so their forced hulls cannot intersect. The checker computes each forced hull as its sets of positive and negative rows and rejects a nonempty intersection of both projections for two different wires.

## One unit of slack

Suppose m=s. Any completion without NOT is monotone over its frontier, even if a wire has several uses. A completion with a NOT incurs the entire unit of slack, because NOT can reduce width by at most zero. Consequently there is exactly one NOT, it retires its operand, and every binary gate retires both operands. The formula obtained has one occurrence per frontier wire. By De Morgan, changing the sign of the wires underneath the NOT makes the formula monotone. Every opposite-label pair must then be separated forward under some common choice of polarities. It is sound to reject if all-positive separation fails and no sign choice covers every pair. At greater slack the checker uses only ordinary bidirectional separation.

## Replay coverage

For every budget below the witness gate count, the checker verifies all 128 subsets of the input frontier and every successor of each listed positive-budget state. A viable root or successor must be listed in the appropriate bucket. A singleton equal to the target causes verification to fail immediately. This includes a terminal reached with unused budget. This finite induction excludes every smaller normalized witness. The generator uses a different traversal and different implementations of the hull and sign checks. A cap or candidate found on sample rows is an inconclusive search result until a full witness or valid closure has been replayed.

These are computational certificates with a mathematical normalization and pruning argument. Lean kernel admission is a separate task.

## Initial dense pilot

The earlier frontier run hit its 33,000-state cap for these cases. With the additional tests, the retained lists and independent closure counts were as follows.

| Table | Minimum gates | Listed states | Replay obligations |
| --- | ---: | ---: | ---: |
| L-meta-114458 | 11 | 4,372 | 607,150 |
| L-meta-114586 | 11 | 5,344 | 741,825 |
| L-meta-114906 | 11 | 4,155 | 579,665 |

The later pass also found a 10-gate AND/OR witness for L-meta-114605, whose initial witness had 11 gates. A fresh closure through budget nine used 335 listed states and 45,871 replay obligations. For L-meta-114667 the same improvement used 189 states and 27,736 obligations. Each lower and upper check in these examples used all 128 rows.
