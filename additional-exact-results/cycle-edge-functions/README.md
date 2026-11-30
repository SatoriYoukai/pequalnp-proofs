# Exact monotone circuit sizes for the 5-cycle and 6-cycle

The edge functions of the 5-cycle and 6-cycle require exactly **7** and
**8** gates, respectively, in the project's monotone fan-in-at-most-two
circuit model. In each case a minimum circuit exists whose AND gates
reject every singleton. This verifies two instances of the lower bound
from the positive statement L-meta-4318. It leaves the general claim and
its proposed refutation L-meta-4319 open.

## Replay

Run the following from this directory with Python 3.10 or later. The
script uses only the standard library.

```sh
python verify_cycles.py
```

The script evaluates the upper netlists on all 32 and 64 input masks,
checks that their AND gates reject singleton supports, regenerates both
lower-bound formulas, and verifies the included binary LRAT proofs by
reverse unit propagation. Each proof ends by deriving the empty clause.
This is a stand-alone computational check with a mathematical explanation
of the circuit encoding below. There is no Lean formalization of this
encoding in this directory.

## Circuit model and upper bounds

For `n` inputs the input wires are numbered from `0` to `n-1`. Gate
`j` adds wire `n+j`, and the declared output wire may be any index.
Gate operations are AND and OR and can read zero, one or two input
wires. An unavailable read evaluates to false. The gate count includes
all gates and excludes input wires. These conventions are defined by
`Circuit.wires`, `Circuit.eval`, `Circuit.size`, and `Monotone2` in the
project. [Circuit definitions](https://github.com/open-goat/pequalnp-proofs/blob/09b62e0958281e4132c9ba0e3d9434cfc9d27217/lean/PEqualNP/Defs/CircuitLowerBounds.lean) · [Monotone model](https://github.com/open-goat/pequalnp-proofs/blob/09b62e0958281e4132c9ba0e3d9434cfc9d27217/lean/PEqualNP/Defs/MetaComplexityLgpMono.lean)

Vertices are numbered around each cycle. The upper circuits implement
the following formulas with binary gates. Their explicit ordered
netlists are in `UPPER_NETLISTS` and use the final wire as output.

```text
C5  ((x0 AND (x1 OR x4)) OR (x2 AND (x1 OR x3))) OR (x3 AND x4)
C6  ((x0 AND (x1 OR x5)) OR (x2 AND (x1 OR x3))) OR (x4 AND (x3 OR x5))
```

Distributing the ANDs gives exactly the edge terms of each cycle. Each
AND requires two distinct active vertices. A cover of an `n`-cycle
needs at least `ceil(n/2)` vertices since each covers at most
two edges. The displayed circuits use covers of size three and attain
the star bound `n + ceil(n/2) - 1`.

## Lower bounds

First simplify a candidate circuit in the project model. Replace
unavailable reads by false, and propagate constants through other
gates. Zero-input AND gives true, and zero-input OR gives false.
Bypass copies and collapse gates with repeated input wires. Restrict
the circuit to the output's dependency cone. The cycle edge function
is neither constant nor a projection, so the simplified output is a
gate and can be placed last. All remaining gates read exactly two
distinct earlier wires. This uses at most as many gates as the
original circuit.

If necessary, pad the simplified circuit up to the tested size with
unused copies of its first gate before the output. With a sole output
gate, place copies of that gate before it. Cycle rotations preserve
the target function, so first-gate input pairs can be restricted to the
lexicographically least sorted pair in each rotation orbit.

The CNF tests six gates for C5 and seven for C6. Its input rows are all
edge pairs and all maximal independent supports. A positive support
contains an edge pair and a negative support lies inside a maximal
independent support. Monotonicity therefore makes these rows sufficient.

For each row and wire the encoding has a variable for that wire's
value. For each gate and each allowed pair and operation it has a
selector. A selected option imposes the exact AND or OR truth table
on every row through the three standard implication clauses. An
at-least-one clause applies to the selectors for each gate. If more
than one option is selected, any one can be read back because all
selected options agree with the recorded values. Unit clauses fix
the inputs and the last wire's target value on each row. Evaluation
of a normalized circuit yields a satisfying assignment, and a
satisfying assignment yields a normalized circuit by picking one
true selector per gate. Unsatisfiability rules out every smaller
circuit by the simplification and padding argument.

## Formula and proof provenance

Generate the exact LF-terminated DIMACS files and independently replay
the proofs in one command.

```sh
python verify_cycles.py --emit-cnf generated
```

The bundled proofs were generated with CaDiCaL 2.1.2. The commands
below were rerun on the emitted files and returned UNSAT (exit 20),
reproducing the uncompressed proof hashes byte for byte on the
generation build.

```sh
cadical -q --lrat --check --checkproof=2 generated/cycle5.cnf generated/cycle5.lrat
cadical -q --lrat --check --checkproof=2 generated/cycle6.cnf generated/cycle6.lrat
```

| File | SHA-256 |
| --- | --- |
| cycle5.cnf | `44aeda7551668656d413f43c86e4ed2dc17ac85997baf87dc7da09d7c3748689` |
| cycle6.cnf | `55d105921acd2a165e7d3c4a5522d4afe0b0513f0bdabb521ca5ebb01780cde6` |
| cycle5.lrat | `7aac0bbda5fadb613758a504d604d162ffcb33c0ae3b8f8917ff7502c0088ff9` |
| cycle6.lrat | `c02381f84af1d37145e2b4b5eebee59d3154e373bc43c2b17fc830dc88adaec5` |
| cycle5.lrat.gz | `5fc8064afeccd1dfa6adb252ddade913e09e995a5de4cc900eb413593bcc0795` |
| cycle6.lrat.gz | `665cea1eb5f0ac0284d87bfc89103c2015357497273c8ef9ec17e38511d30fbe` |
