# AND/OR upper witnesses

[source IDs and titles](sources.csv) record only the public problem text required for replay. The verifier cross-checks them against [the circuits](witnesses.json) and [the gate counts](bounds.csv). The decimal table values are encoded as strings to preserve all 128 bits. Each gate is [operation, left, right], and the out field gives the output wire.

| AND/OR gates | Witnesses |
| ---: | ---: |
| 9 | 34 |
| 10 | 132 |
| 11 | 189 |
| 12 | 6 |
| **Total** | **361** |

The verifier independently evaluates every one of the 128 inputs per witness and checks the counts of two reference circuits per table. Those reference circuits are shared, left-associated versions of the prime-minterm DNF and prime-maxterm CNF. Each listed witness uses fewer gates than either reference construction. See the census directory for matching lower bounds where available.
