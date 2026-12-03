# Nonogram Solver — make.fun entry

Exact nonogram solver for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202).

`main.ts` (Node 22, no dependencies) reads every puzzle under
`$MAKEFUN_INPUT_DIR` (default `/input`) and writes `solution.txt` per puzzle
under `$MAKEFUN_OUTPUT_DIR` (default `/output`).

Method: exact DP line propagation to fixpoint, full probing at every search
node (both values of a cell are tried; a contradiction forces the other),
and DFS branching on the most constrained line's most balanced cell, chosen
with a counting DP. All budgets are deterministic work budgets — the program
never reads the clock — so repeated runs are byte-identical. Every puzzle
always gets a format-valid answer grid.

License: MIT.
