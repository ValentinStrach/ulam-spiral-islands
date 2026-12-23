/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-! Definitions: the Ulam spiral `num`, primality, adjacency, and the finite search used by the proof. -/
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

def nbrs (c : Int × Int) : List (Int × Int) :=
  [(c.1+1, c.2), (c.1-1, c.2), (c.1, c.2+1), (c.1, c.2-1)]

def grow (good : Int × Int → Bool) : Nat → List (Int × Int) → List (Int × Int)
  | 0, L => L
  | n+1, L =>
    match (L.flatMap nbrs).find? (fun d => good d && !(L.contains d)) with
    | some d => grow good n (L ++ [d])
    | none => L

def smallPrimes : List Int := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]
def certNP (n : Int) : Bool := decide (n < 2) || smallPrimes.any (fun d => decide (d < n) && n % d == 0)
def primeB (n : Int) : Bool := decide (2 ≤ n) && (List.range n.toNat).all (fun d => decide (d < 2) || (n % (d:Int) != 0))

def goodSmall (o : Int × Int) (δ : Int × Int) : Bool := certNP (num (o.1+δ.1) (o.2+δ.2))
def inWin (δ : Int × Int) : Bool := decide (-7 ≤ δ.1 ∧ δ.1 ≤ 7 ∧ -7 ≤ δ.2 ∧ δ.2 ≤ 7)
def cert30 (r : Int) : Bool := r % 2 == 0 || r % 3 == 0 || r % 5 == 0
def goodBig (P : Int × Int) (δ : Int × Int) : Bool := inWin δ && cert30 (num (P.1+δ.1) (P.2+δ.2) % 30)

def okSmall (x y : Int) : Bool :=
  num x y % 2 != 1 || primeB (num x y) || decide (13 ≤ (grow (goodSmall (x,y)) 12 [(0,0)]).length)
def okBig (P : Int × Int) : Bool :=
  num P.1 P.2 % 2 != 1 || decide (13 ≤ (grow (goodBig P) 12 [(0,0)]).length)

def rng (a b : Int) : List Int := (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + (i : Int))

def smallCheck : Bool := (rng (-14) 14).all fun x => (rng (-14) 14).all fun y => okSmall x y
def bigCheckA : Bool := (rng 0 29).all fun r => (rng 0 29).all fun s =>
  okBig (r+60, s) && okBig (r, s-90) && okBig (r, s+60) && okBig (r-90, s)
def bigCheckB : Bool := (rng 0 29).all fun r => (rng (-14) 14).all fun c =>
  okBig (r+30, c-(r+30)) && okBig (r-60, c-(r-60)) && okBig (r+30, r+30-c) && okBig (r-60, r-60-c)

def IsPrime (n : Int) : Prop := 2 ≤ n ∧ ∀ d : Int, 2 ≤ d → d < n → ¬ d ∣ n

def Adj (a b : Int × Int) : Prop := (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1

end UlamIslands
