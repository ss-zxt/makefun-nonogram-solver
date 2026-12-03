# nonogram solver

A nonogram (paint-by-numbers) solver: exact line solving by a counting
dynamic program (one pass over a line yields its forced cells and its number
of completions), dirty-queue propagation to a fixed point, full probing
(every unknown cell tried both ways; contradictions fixed, common deductions
merged), and depth-first search that branches on the most constrained line
and cell. Puzzles are taken smallest first under one shared work budget
counted in line-DP evaluations — never the clock — so repeated runs write
identical bytes. Node.js built-ins only.

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ss-zxt/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ss-zxt/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
