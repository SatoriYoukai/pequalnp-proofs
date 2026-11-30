# Second circuit census

This census covers 126 newly observed increasing seven-input truth tables. The witness file lists full AND/OR circuits. A table is serialized as a decimal integer whose bit r is its output at input x_i = bit i of r. Wires 0 through 6 are inputs. Each gate is [operator, left wire, right wire], and its wire number is 7 plus its zero-based gate index.

Run `python replay.py` here with Python 3. The replay checks every witness on all 128 assignments. Each file in frontiers gives a finite exclusion for all budgets smaller than its corresponding witness. The samples exhibit all seven essential inputs, so budgets below 6 are excluded by the fan-in-two counting bound. The frontier checks cover every budget from 6 through the reported exclusion with AND, OR, and NOT.

manifest.txt lists the files needed for replay.
