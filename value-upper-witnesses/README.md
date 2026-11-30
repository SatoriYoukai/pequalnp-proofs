# Seven-input exact-value circuit witnesses

This corpus contains one fan-in-two circuit for each of 1,964 seven-input exact-value truth tables. Each circuit establishes the displayed upper bound. An exact value also requires a matching lower bound.

Each JSON line gives a unit ID, decimal truth table, gate count, polarity, gate list, and output wire. Wires 0–6 hold the input bits. Gate j writes wire 7+j, and a gate may read earlier wires. An AND or OR record has two operands. A NOT record has one operand. On assignment r, input i is bit i of r and the expected output is bit r of the table.

Run `python verify.py` to evaluate the supplied circuits on all 251,392 assignments and check gate counts and the absence of duplicate IDs or tables. The verifier uses Python’s standard library.
