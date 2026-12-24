# Islands of non-primes in the Ulam spiral

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25561037.svg)](https://doi.org/10.5281/zenodo.25561037)

Archived on Zenodo: version 1.0.0 [10.5281/zenodo.25561038](https://doi.org/10.5281/zenodo.25561038), all versions [10.5281/zenodo.25561037](https://doi.org/10.5281/zenodo.25561037).

Preprint (not peer reviewed): [alphaXiv 2612.ulam-spiral-nonprime-islands](https://www.alphaxiv.org/abs/2612.ulam-spiral-nonprime-islands), DOI [10.83249/79bv-vj51](https://doi.org/10.83249/79bv-vj51).

Lean theorems registered with Palomar on 24 December 2026: [PALOMAR-2026-12-24-000133](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000133&version=1) (two theorems, commit `e70447e`). Registration is a mechanical check of the proofs; it is not a peer review.

Write the positive integers in a square spiral (1 at the centre, 2 to its right, then counterclockwise) and treat every prime as a wall. An **island** is a finite, connected group of non-prime cells (cells sharing a side) whose neighbours outside the group are all prime, and which does not contain 1.

Ya-Ping Lu conjectured in OEIS [A341541](https://oeis.org/A341541) (2021) that there is no island of two or more cells. A 13-cell island centred at 1017680554182029066 was given on Left to Solve in November 2026 ([lefttosolve2/open-math-agents pull request 43329](https://github.com/lefttosolve2/open-math-agents/pull/43329), reviewed in issue 184694).

This repository contains:

1. **Theorem (Lean 4, no Mathlib).** Every island of at least two cells has at least 13 cells (`UlamIslands.ulam_island_ge_13`). So the island of November 2026 has the least possible size.
2. **A new 13-cell island, centred at 17758354335566**, at coordinates (−2107033, 23824). The number is about 57 000 times smaller than 1017680554182029066, and the island is about 240 times closer to the centre (ring 2 107 033 against 504 400 772).
3. **Computations.** Up to 24 cells, the only possible shape of an island is the 13-cell diamond. All diamonds on rings 1 to 2 107 033 were examined (sides and corners). So, to our knowledge, the island above is the **first island of 2 to 24 cells, going outwards from the centre**. An island of 25 cells or more between about 1.02·10¹¹ and 1.78·10¹³ is not excluded.

## The new island

The 13 cells are the cells at distance at most 2 from the centre (taxicab distance); the 12 walls are prime.

| offset | value | | offset | value |
|---|---:|---|---|---:|
| (−3, 0) | 17758404904397 | | (3, 0) | 17758303766807 |
| (−2, −1) | 17758388048113 | | (2, −1) | 17758320623053 |
| (−2, 1) | 17758388048111 | | (2, 1) | 17758320623051 |
| (−1, −2) | 17758371191837 | | (1, −2) | 17758337479307 |
| (−1, 2) | 17758371191833 | | (1, 2) | 17758337479303 |
| (0, −3) | 17758354335569 | | (0, 3) | 17758354335563 |

Checked with sympy and with the neighbour function `neib()` of the program published in A341541 (`code/verif_nouvelle_ile.py`, `code/verif_oeis_voisins.py`, outputs in `data/`), and with GNU `factor` on all 25 numbers.

## Lean

`lake build` (Lean 4.36.0, about 4 minutes, mostly the kernel checks of `UlamIslands/Checks.lean`). `Challenge.lean` holds the definitions and statements with `sorry`; `Solution.lean` imports the proofs. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The finite computations are checked with `decide +kernel`, not `native_decide`.

Plan of the proof: (1) `num x y ≡ x + y + 1 (mod 2)`, so two adjacent cells have different parities and an island of two cells or more contains an odd cell; a neighbour of an island cell that is not prime lies in the island, so the four (even) neighbours of an odd cell are in the island unless one of them is the cell (1, 0), which holds 2. Apart from 1, which an island does not contain by definition, the only odd non-prime cell next to 2 is 9, at (1, −1) (the two other neighbours, 3 and 11, are prime); it lies in the window of step (2). The Lean proof does not use the evenness of the neighbours: from an odd cell it only adds cells whose non-primality is certified by a divisor (2 never is), so 2 is always treated as a wall; (2) near the centre (|x|, |y| ≤ 14) a breadth-first search finds 13 cells whose non-primality is certified by a small divisor; (3) elsewhere, `num` modulo 30 only depends on (x mod 30, y mod 30) and on the quarter of the plane cut by the diagonals, which does not change in a window of radius 7 as long as the position relative to the diagonals is kept, so each class has a representative in a finite box, where the same search uses only cells divisible by 2, 3 or 5.

Not in Lean: the primality of the walls of the two islands, the shape classification up to 24 cells, and the searches.

## Code and data (`code/`, `data/`; comments in French)

- `spiral.py`: the spiral; `verif.py`, `verif_nouvelle_ile.py`, `verif_oeis_voisins.py`: checks of the two islands.
- `iles.c`, `iles2.c`: exhaustive search, no island of 2 to 80 cells up to ring 160 000 (numbers below about 1.02·10¹¹); `data/exhaustive/`.
- `admissible.py`, `obstruction.py`, `export_formes.py`, `formes.c`, `compte.py`, `diag25.py`, `diamants.py`: shapes of islands and obstructions modulo 3, 5 and 7 (`data/obstruction_moins_de_13.txt`, `formes8_resultats.txt`, `formes9_res.txt`, `formes25_diagonale.txt`, `losanges.txt`).
- `losange.c` (sides, rings 1 to 5 000 000) and `coins.c` (near corners, rings 3 to 2 107 034): search for 13-cell diamonds (`data/L_*.txt`, `data/coins_*.txt`).
- `heuristique.py`: Bateman–Horn type estimate; it predicted the first 13-cell island between 10¹³ and 10¹⁴.

## Contributions

Directed by Valentin Strach. The searches, programs, proofs, Lean code and text were produced by Claude Opus 5.5 (Anthropic) under his direction. Not peer reviewed. Article (French): https://progresser-en-maths.com/spirale-d-ulam/
