# L-meta-112317 computational progress

The truth table is 340282366920938463371140885898411900928. The table index is the bit sum of the seven inputs with input 0 as the least significant bit. Each binary AND, binary OR, or unary NOT costs one gate.

The current interval is 11 through 13 gates. Run `python verify.py` from this directory with Python 3.10 or later. The verifier replays two distinct 13-gate circuits on all 128 rows and checks a finite frontier that excludes ten or fewer gates on a 48-row sample. The sample includes a pair witnessing dependence on each input. It checks 39,769 states and 2,320,247 successor edges. The separate six-input circuit has 11 gates and matches all 64 rows of the restriction x2=0. The variable indices in that circuit omit x2 and retain the other variables in increasing order.

For the lower bound, take a smallest circuit that agrees with the sample. Such a circuit can eliminate dead gates, constant wires and duplicate sample signatures by propagation and replacement. Read it in topological order, retaining each wire until its last use. Each frontier step evaluates one gate and optionally drops its operands, and a frontier with s gates left must have at most s+1 live wires because each binary gate can reduce the width by at most one. Two opposite-label rows must be distinguished by some live wire. At width s+1 all remaining gates must be binary, so a distinguishing wire must also have the positive-over-negative orientation for each such row pair. The verifier checks every transition that survives these rules and confirms the target is unreachable.

The file `rows.json` records the 48-row sample. The Python verification is computational evidence. The exact value and the Lean kernel proof are open.
