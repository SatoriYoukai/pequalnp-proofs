# Gate elimination and exact small circuits

This bundle gives computational circuit-size evidence for 1,965 value problems. Each input table is a nonnegative integer. Bit r is the value at assignment r, with input 0 the least significant bit of r. Binary AND, binary OR, and unary NOT each cost one gate.

- `matched.json` contains 87 exact circuit sizes, each with a full-table upper witness and a lower-bound proof tree. The sizes are 11 for 68 rows, 12 for 18, and 13 for one. The optimized synthesis corpus contributes 86 matches. L-meta-114147 uses the additional 12-gate witness included here.
- `census-input.json` gives the unit ID, arity and truth table for the 1,965 rows. `bounds.json` adds a lower bound for each row. The bounds 8, 9, 10, 11, 12 and 13 occur 1, 92, 1,067, 746, 57 and 2 times, respectively.
- `small-classes.json` gives exact sizes for 110 full-support increasing truth-table classes of arity two through five. There are 95 five-input classes. `small-library.json` expands these to the 7,019 ordered full-support tables. Input permutation preserves size. Reversing all inputs and complementing the output also preserves size by interchanging AND and OR while retaining NOT.

Run with Python 3.10 or later from this directory. There are no third-party dependencies.

```text
python verify.py
python verify.py --library
python restrict.py
```

The first command verifies all 87 exact rows, including every input assignment for each circuit and the finite exclusions at the leaves of its restriction tree. The second independently verifies every exact class and the expanded library. The last writes a fresh census to `bounds-replay.json`, which can be compared to `bounds.json`. The library generator `library.py` uses depth-first frontier search. The verifier independently checks impossibility by layered frontier closure. The commands that prove impossibility may take several minutes.

For the recursion, a variable is essential if its two cofactors differ. Fixing an essential input removes at least one gate from a minimum circuit with positive size, because at least one of its direct consumers simplifies. If both cofactors are nonconstant, some fixing removes at least two gates. An input feeding two distinct gates immediately removes both. An input feeding exactly one gate has an absorbing fixing at an AND or OR, and either fixing makes a NOT constant. Since the output cofactor is nonconstant, that constant gate has a later consumer, which also disappears. These arguments work in the presence of NOT gates. Supports of size d need at least d-1 gates by counting edges in the live circuit. An irrelevant input can be fixed without increasing size.

For each leaf exclusion, take a smallest circuit and delete unused gates. Propagate constants and replace any gate whose truth table matches an earlier wire. In a topological ordering, keep each input or wire live until its last use. One future gate can lower the live width by at most one, and when the width is one more than the remaining gate budget, every remaining gate must be binary. A pair of assignments of opposite labels needs distinct live-wire signatures. In the tight-width case it also needs a wire with the positive row strictly above the negative row, since the remaining circuit uses only AND and OR. The verifier exhausts all live-wire transitions surviving these necessary conditions, allowing NOT in every state with budget for it.

These are reproducible finite computational certificates. They do not include Lean kernel proofs.
