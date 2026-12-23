/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UlamIslands.Defs

/-! Parity, congruences modulo 30, reduction to finitely many classes, soundness of the search. -/
@[expose] public section

namespace UlamIslands

set_option linter.deprecated false



def sh (o δ : Int × Int) : Int × Int := (o.1 + δ.1, o.2 + δ.2)

theorem num_parity (x y : Int) : num x y % 2 = (x + y + 1) % 2 := by
  unfold num poly
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem sq_lb (p : Int) : 3*p - 2 ≤ p*p ∧ -3*p - 2 ≤ p*p := by
  have h1 : 0 ≤ (p-1)*(p-2) := by
    rcases Int.le_total p 1 with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rcases Int.le_total p 2 with h' | h'
      · have : p = 1 ∨ p = 2 := by omega
        rcases this with rfl | rfl <;> decide
      · exact Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (p+1)*(p+2) := by
    rcases Int.le_total p (-2) with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · rcases Int.le_total p (-1) with h' | h'
      · have : p = -2 ∨ p = -1 := by omega
        rcases this with rfl | rfl <;> decide
      · exact Int.mul_nonneg (by omega) (by omega)
  constructor <;> grind

theorem num_gt5 (x y : Int) (h : 3 ≤ x ∨ x ≤ -3 ∨ 3 ≤ y ∨ y ≤ -3) : 5 < num x y := by
  have hx := sq_lb x
  have hy := sq_lb y
  unfold num poly
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem poly_cong (α β p q p' q' : Int) (hp : p % 30 = p' % 30) (hq : q % 30 = q' % 30) :
    poly α β p q % 30 = poly α β p' q' % 30 := by
  have ep : p' = p + 30 * ((p' - p) / 30) := by omega
  have eq' : q' = q + 30 * ((q' - q) / 30) := by omega
  generalize (p' - p) / 30 = a at ep
  generalize (q' - q) / 30 = b at eq'
  subst ep; subst eq'
  have : poly α β (p + 30*a) (q + 30*b) = poly α β p q + 30 * (8*a*p + 120*a*a + α*a + β*b) := by
    unfold poly; grind
  rw [this, Int.add_mul_emod_self_left]

theorem num_cong (x y x' y' : Int) (hx : x % 30 = x' % 30) (hy : y % 30 = y' % 30)
    (h0 : (x = 0 ∧ y = 0) ↔ (x' = 0 ∧ y' = 0))
    (h1 : (0 ≤ x - y ∧ 0 < x + y) ↔ (0 ≤ x' - y' ∧ 0 < x' + y'))
    (h2 : (x - y < 0 ∧ 0 ≤ x + y) ↔ (x' - y' < 0 ∧ 0 ≤ x' + y'))
    (h3 : (x - y ≤ 0 ∧ x + y < 0) ↔ (x' - y' ≤ 0 ∧ x' + y' < 0)) :
    num x y % 30 = num x' y' % 30 := by
  unfold num
  by_cases c0 : (x = 0 ∧ y = 0)
  · rw [if_pos c0, if_pos (h0.mp c0)]
  rw [if_neg c0, if_neg (fun h => c0 (h0.mpr h))]
  by_cases c1 : (0 ≤ x - y ∧ 0 < x + y)
  · rw [if_pos c1, if_pos (h1.mp c1)]; exact poly_cong _ _ _ _ _ _ hx hy
  rw [if_neg c1, if_neg (fun h => c1 (h1.mpr h))]
  by_cases c2 : (x - y < 0 ∧ 0 ≤ x + y)
  · rw [if_pos c2, if_pos (h2.mp c2)]; exact poly_cong _ _ _ _ _ _ hy hx
  rw [if_neg c2, if_neg (fun h => c2 (h2.mpr h))]
  by_cases c3 : (x - y ≤ 0 ∧ x + y < 0)
  · rw [if_pos c3, if_pos (h3.mp c3)]; exact poly_cong _ _ _ _ _ _ hx hy
  rw [if_neg c3, if_neg (fun h => c3 (h3.mpr h))]
  exact poly_cong _ _ _ _ _ _ hy hx

/-- Representative of the class of `(X, Y)` (same residues mod 30, same position
relative to the diagonals of the spiral). -/
def canon (X Y : Int) : Int × Int :=
  let r := X % 30; let s := Y % 30; let U := X - Y; let V := X + Y
  if 15 ≤ U then
    (if 15 ≤ V then (r+60, s) else if V ≤ -15 then (r, s-90) else (r+30, V-(r+30)))
  else if U ≤ -15 then
    (if 15 ≤ V then (r, s+60) else if V ≤ -15 then (r-90, s) else (r-60, V-(r-60)))
  else (if 15 ≤ V then (r+30, r+30-U) else (r-60, r-60-U))

theorem canon_spec (X Y : Int) (h : 15 ≤ X ∨ X ≤ -15 ∨ 15 ≤ Y ∨ Y ≤ -15) :
    (canon X Y).1 % 30 = X % 30 ∧ (canon X Y).2 % 30 = Y % 30 ∧
    ((canon X Y).1 - (canon X Y).2 = X - Y ∨
      (15 ≤ (canon X Y).1 - (canon X Y).2 ∧ 15 ≤ X - Y) ∨
      ((canon X Y).1 - (canon X Y).2 ≤ -15 ∧ X - Y ≤ -15)) ∧
    ((canon X Y).1 + (canon X Y).2 = X + Y ∨
      (15 ≤ (canon X Y).1 + (canon X Y).2 ∧ 15 ≤ X + Y) ∨
      ((canon X Y).1 + (canon X Y).2 ≤ -15 ∧ X + Y ≤ -15)) := by
  unfold canon
  by_cases h1 : 15 ≤ X - Y <;> by_cases h2 : X - Y ≤ -15 <;> by_cases h3 : 15 ≤ X + Y <;>
    by_cases h4 : X + Y ≤ -15 <;> simp only [h1, h2, h3, h4, if_true, if_false, and_true, and_false, or_false, false_or] <;> omega

theorem transfer (X Y a b : Int) (h : 15 ≤ X ∨ X ≤ -15 ∨ 15 ≤ Y ∨ Y ≤ -15)
    (ha : -7 ≤ a ∧ a ≤ 7) (hb : -7 ≤ b ∧ b ≤ 7) :
    num (X + a) (Y + b) % 30 = num ((canon X Y).1 + a) ((canon X Y).2 + b) % 30 := by
  obtain ⟨h1, h2, h3, h4⟩ := canon_spec X Y h
  generalize (canon X Y).1 = X' at *
  generalize (canon X Y).2 = Y' at *
  apply num_cong <;> omega

theorem mem_rng (a b t : Int) (h1 : a ≤ t) (h2 : t ≤ b) : t ∈ rng a b := by
  unfold rng
  rw [List.mem_map]
  refine ⟨(t - a).toNat, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · omega

theorem certNP_sound (n : Int) (h : certNP n = true) : ¬ IsPrime n := by
  intro ⟨h2, hd⟩
  unfold certNP at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rcases h with h | ⟨d, hdm, hdn, hmod⟩
  · omega
  · have : 2 ≤ d := by
      simp [smallPrimes] at hdm; omega
    exact hd d this hdn (Int.dvd_of_emod_eq_zero hmod)

theorem primeB_sound (n : Int) (h : primeB n = true) : IsPrime n := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hd2 hdn hdv => ?_⟩
  have := h.2 d.toNat (by omega)
  rcases this with h' | h'
  · omega
  · apply h'
    have : ((d.toNat : Nat) : Int) = d := by omega
    rw [this]; exact Int.emod_eq_zero_of_dvd hdv

theorem adj_of_mem_nbrs (e d : Int × Int) (h : d ∈ nbrs e) (o : Int × Int) :
    Adj (sh o e) (sh o d) := by
  unfold nbrs at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  unfold Adj sh
  rcases h with rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem grow_sound (S : List (Int × Int)) (o : Int × Int) (good : Int × Int → Bool)
    (hgood : ∀ δ, good δ = true → ¬ IsPrime (num (sh o δ).1 (sh o δ).2))
    (hclosed : ∀ c ∈ S, ∀ d, Adj c d → d ∉ S → IsPrime (num d.1 d.2)) :
    ∀ (n : Nat) (L : List (Int × Int)), (∀ δ ∈ L, sh o δ ∈ S) → L.Nodup →
      (∀ δ ∈ grow good n L, sh o δ ∈ S) ∧ (grow good n L).Nodup := by
  intro n
  induction n with
  | zero => intro L h1 h2; exact ⟨h1, h2⟩
  | succ n ih =>
    intro L h1 h2
    unfold grow
    split
    · rename_i d hd
      have hp := List.find?_some hd
      have hm := List.mem_of_find?_eq_some hd
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hp
      rw [List.mem_flatMap] at hm
      obtain ⟨e, he, hde⟩ := hm
      apply ih
      · intro δ hδ
        rw [List.mem_append] at hδ
        rcases hδ with hδ | hδ
        · exact h1 δ hδ
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
          subst hδ
          by_cases hin : sh o δ ∈ S
          · exact hin
          · exact absurd (hclosed _ (h1 e he) _ (adj_of_mem_nbrs e δ hde o) hin) (hgood δ hp.1)
      · rw [List.nodup_append]
        refine ⟨h2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; subst hab; exact hp.2 ha
    · exact ⟨h1, h2⟩

theorem len_le (o : Int × Int) : ∀ (L S : List (Int × Int)), L.Nodup → (∀ δ ∈ L, sh o δ ∈ S) →
    L.length ≤ S.length := by
  intro L
  induction L with
  | nil => intro S _ _; simp
  | cons x L ih =>
    intro S hn hs
    rw [List.nodup_cons] at hn
    have hx : sh o x ∈ S := hs x (List.mem_cons_self ..)
    have := ih (S.erase (sh o x)) hn.2 (by
      intro δ hδ
      rw [List.mem_erase_of_ne]
      · exact hs δ (List.mem_cons_of_mem _ hδ)
      · intro heq
        apply hn.1
        have : δ = x := by
          unfold sh at heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (by omega) (by omega)
        exact this ▸ hδ)
    rw [List.length_erase_of_mem hx] at this
    have : 0 < S.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

end UlamIslands
