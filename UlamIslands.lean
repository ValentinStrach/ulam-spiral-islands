/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UlamIslands.Lemmas
public import UlamIslands.Checks

/-! # Islands of non-primes in the Ulam spiral have at least 13 cells -/
@[expose] public section

namespace UlamIslands

set_option linter.deprecated false

set_option linter.deprecated false

theorem okBig_canon (X Y : Int) (h : 15 ≤ X ∨ X ≤ -15 ∨ 15 ≤ Y ∨ Y ≤ -15) :
    okBig (canon X Y) = true := by
  have hA := bigA_ok
  have hB := bigB_ok
  unfold bigCheckA at hA
  unfold bigCheckB at hB
  rw [List.all_eq_true] at hA hB
  have hr := mem_rng 0 29 (X % 30) (by omega) (by omega)
  have hs := mem_rng 0 29 (Y % 30) (by omega) (by omega)
  have A := List.all_eq_true.mp (hA _ hr)
  have B := List.all_eq_true.mp (hB _ hr)
  unfold canon
  by_cases h1 : 15 ≤ X - Y <;> by_cases h2 : X - Y ≤ -15 <;> by_cases h3 : 15 ≤ X + Y <;>
    by_cases h4 : X + Y ≤ -15 <;>
    simp only [h1, h2, h3, h4, if_true, if_false]
  all_goals first
    | omega
    | (have t := A _ hs; simp only [Bool.and_eq_true] at t
       first | exact t.1.1.1 | exact t.1.1.2 | exact t.1.2 | exact t.2)
    | (have t := B (X + Y) (mem_rng (-14) 14 _ (by omega) (by omega)); simp only [Bool.and_eq_true] at t
       first | exact t.1.1.1 | exact t.1.1.2 | exact t.1.2 | exact t.2)
    | (have t := B (X - Y) (mem_rng (-14) 14 _ (by omega) (by omega)); simp only [Bool.and_eq_true] at t
       first | exact t.1.1.1 | exact t.1.1.2 | exact t.1.2 | exact t.2)

/-- **Main theorem.** In the Ulam spiral (1 at (0,0), 2 at (1,0), counterclockwise),
let `S` be a finite list of cells containing only non-primes and closed under
non-prime neighbours (every neighbour of a cell of `S` that is not in `S` is prime).
If `S` contains two adjacent cells, then `S` has at least 13 cells.
In particular every island of at least two non-primes has at least 13 cells. -/
theorem ulam_island_ge_13 (S : List (Int × Int))
    (hnp : ∀ c ∈ S, ¬ IsPrime (num c.1 c.2))
    (hclosed : ∀ c ∈ S, ∀ d, Adj c d → d ∉ S → IsPrime (num d.1 d.2))
    (hpair : ∃ a ∈ S, ∃ b ∈ S, Adj a b) : 13 ≤ S.length := by
  obtain ⟨a, ha, b, hb, hab⟩ := hpair
  have hodd : ∃ o ∈ S, num o.1 o.2 % 2 = 1 := by
    have pa := num_parity a.1 a.2
    have pb := num_parity b.1 b.2
    unfold Adj at hab
    by_cases h : num a.1 a.2 % 2 = 1
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, by omega⟩
  obtain ⟨o, ho, hoodd⟩ := hodd
  have h0 : ∀ δ ∈ [((0:Int), (0:Int))], sh o δ ∈ S := by
    intro δ hδ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    subst hδ; unfold sh; simpa using ho
  have hn0 : [((0:Int), (0:Int))].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  by_cases hsmall : -14 ≤ o.1 ∧ o.1 ≤ 14 ∧ -14 ≤ o.2 ∧ o.2 ≤ 14
  · have hS := small_ok
    unfold smallCheck at hS
    have hok := List.all_eq_true.mp (List.all_eq_true.mp hS _
      (mem_rng (-14) 14 o.1 (by omega) (by omega))) _ (mem_rng (-14) 14 o.2 (by omega) (by omega))
    unfold okSmall at hok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    rcases hok with (h | h) | h
    · exact absurd hoodd h
    · exact absurd (primeB_sound _ h) (hnp o ho)
    · have hg := grow_sound S o (goodSmall o) (fun δ hδ => certNP_sound _ hδ) hclosed 12 _ h0 hn0
      exact Nat.le_trans h (len_le o _ S hg.2 hg.1)
  · have hbig : 15 ≤ o.1 ∨ o.1 ≤ -15 ∨ 15 ≤ o.2 ∨ o.2 ≤ -15 := by omega
    have hok := okBig_canon o.1 o.2 hbig
    unfold okBig at hok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    have t0 := transfer o.1 o.2 0 0 hbig (by omega) (by omega)
    simp only [Int.add_zero] at t0
    rcases hok with h | h
    · apply absurd _ h
      rw [← Int.emod_emod_of_dvd (num _ _) (show (2:Int) ∣ 30 by decide), ← t0,
        Int.emod_emod_of_dvd _ (show (2:Int) ∣ 30 by decide)]
      exact hoodd
    · have hgood : ∀ δ, goodBig (canon o.1 o.2) δ = true →
          ¬ IsPrime (num (sh o δ).1 (sh o δ).2) := by
        intro δ hδ
        unfold goodBig inWin cert30 at hδ
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hδ
        obtain ⟨hw, hc⟩ := hδ
        have tr := transfer o.1 o.2 δ.1 δ.2 hbig ⟨hw.1, hw.2.1⟩ ⟨hw.2.2.1, hw.2.2.2⟩
        unfold sh
        simp only
        have g5 := num_gt5 (o.1 + δ.1) (o.2 + δ.2) (by omega)
        intro ⟨_, hd⟩
        rw [← tr] at hc
        rcases hc with (hc | hc) | hc
        · exact hd 2 (by decide) (by omega) (Int.dvd_of_emod_eq_zero
            (by rw [← Int.emod_emod_of_dvd _ (show (2:Int) ∣ 30 by decide)]; exact hc))
        · exact hd 3 (by decide) (by omega) (Int.dvd_of_emod_eq_zero
            (by rw [← Int.emod_emod_of_dvd _ (show (3:Int) ∣ 30 by decide)]; exact hc))
        · exact hd 5 (by decide) (by omega) (Int.dvd_of_emod_eq_zero
            (by rw [← Int.emod_emod_of_dvd _ (show (5:Int) ∣ 30 by decide)]; exact hc))
      have hg := grow_sound S o (goodBig (canon o.1 o.2)) hgood hclosed 12 _ h0 hn0
      exact Nat.le_trans h (len_le o _ S hg.2 hg.1)

/-- The first ten cells, and the centres of the two known 13-cell islands. -/
theorem num_first_cells :
    [num 0 0, num 1 0, num 1 1, num 0 1, num (-1) 1, num (-1) 0, num (-1) (-1), num 0 (-1),
      num 1 (-1), num 2 (-1)] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ∧
    num 490354099 504400772 = 1017680554182029066 ∧ num (-2107033) 23824 = 17758354335566 := by
  decide

end UlamIslands
