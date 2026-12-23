/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Islands of non-primes in the Ulam spiral: statement

Write the integers in a square spiral: `1` at `(0,0)`, `2` at `(1,0)`, then counterclockwise
(`3` at `(1,1)`, `4` at `(0,1)`, `5` at `(-1,1)`, …). Primes are walls; one walks between cells
sharing a side. An *island* is a finite set of non-prime cells, connected, whose neighbours
outside the set are all prime. Ya-Ping Lu (OEIS A341541, 2021) conjectured that there is no island
of two or more cells; a 13-cell island centred at 1017680554182029066 was given on
Left to Solve (pull request 43329, November 2026).

`ulam_island_ge_13`: every island with at least two cells has at least 13 cells. The statement is
slightly stronger: it does not require connectedness, only two adjacent cells, and `S` may
contain repetitions.

`num` is written with one polynomial per quarter of the plane cut by the two diagonals;
`num_one_zero` and the following checks pin down the convention.
-/

@[expose] public section

namespace UlamIslands

/-- `poly α β p q = 4p² + αp + βq + 1`. -/
def poly (α β p q : Int) : Int := 4*(p*p) + α*p + β*q + 1

/-- Ulam spiral: 1 at (0,0), 2 at (1,0), counterclockwise. -/
def num (x y : Int) : Int :=
  if x = 0 ∧ y = 0 then 1
  else if 0 ≤ x - y ∧ 0 < x + y then poly (-3) 1 x y
  else if x - y < 0 ∧ 0 ≤ x + y then poly (-1) (-1) y x
  else if x - y ≤ 0 ∧ x + y < 0 then poly (-1) (-1) x y
  else poly (-3) 1 y x

def IsPrime (n : Int) : Prop := 2 ≤ n ∧ ∀ d : Int, 2 ≤ d → d < n → ¬ d ∣ n

def Adj (a b : Int × Int) : Prop := (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1

/-- The first ten cells, and the centre of the island of Left to Solve. -/
theorem num_first_cells :
    [num 0 0, num 1 0, num 1 1, num 0 1, num (-1) 1, num (-1) 0, num (-1) (-1), num 0 (-1),
      num 1 (-1), num 2 (-1)] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ∧
    num 490354099 504400772 = 1017680554182029066 ∧ num (-2107033) 23824 = 17758354335566 := by
  sorry

/-- **Main theorem.** A list of non-prime cells, closed under non-prime neighbours, that
contains two adjacent cells has at least 13 cells. -/
theorem ulam_island_ge_13 (S : List (Int × Int))
    (hnp : ∀ c ∈ S, ¬ IsPrime (num c.1 c.2))
    (hclosed : ∀ c ∈ S, ∀ d, Adj c d → d ∉ S → IsPrime (num d.1 d.2))
    (hpair : ∃ a ∈ S, ∃ b ∈ S, Adj a b) : 13 ≤ S.length := by
  sorry

end UlamIslands
