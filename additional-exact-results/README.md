# Three exact 11-gate results

## L-meta-113496 and L-meta-113027

Fix one essential input of a circuit for a function whose two resulting cofactors are nonconstant. At least one of the two restrictions removes at least two gates. To see this, use a normalized circuit with every output-cone gate live and with distinct operands at every binary gate. If two or more gates consume the input directly, each simplifies under either fixed value. Otherwise, fix the input so its single consumer becomes constant. For AND or OR there is a controlling value, and for NOT either value suffices. The consumer cannot be the output under that restriction because the cofactor is nonconstant. Propagation therefore eliminates the consumer and at least one gate that uses its output.

The certificates apply the argument along three specified coordinates. Both restrictions of every intermediate function are nonconstant and distinct. An alleged seven-input circuit of size at most ten would therefore yield at least one four-input restriction of size at most four. The verifier enumerates all tables realizable by at most four gates on four inputs, propagating constants and omitting duplicate generated signatures. It excludes all eight terminal restrictions for each table. The stored 11-gate AND/OR circuits match all 128 rows.

## L-meta-113241

An 11-gate witness computes table 340282366920627684543579196554337058816. Fixing the essential input x0 to zero removes at least one gate and produces the six-input table 18446724973922877440. The verifier checks that the permutation (4, 5, 3, 2, 1, 0) turns it into table 16927035286538995848. An unrestricted circuit of size at most ten would induce one of size at most nine for that permuted table, whose exact size is ten by the accepted upstream theorem. Replay checks the witness, restriction and permutation. [Accepted six-input Lean source](https://github.com/open-goat/pequalnp-proofs/blob/d6dc2d7fc8596147815d9cc79912cca123642ebd/lean/PEqualNP/Outside/V_meta_75908__k10.lean)
