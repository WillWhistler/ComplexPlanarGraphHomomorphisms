module

public import SymPlGH.Evaluation.Odd.Overlap.ProductOverlap

/-!
# Koszul exponents of position lists

Theorem 15.22 (both products are carried to the order of the word by graded
permutations).

The Koszul exponent of a list of positions, for a parity function `q` on positions, is the sum
of `q x q y` over the pairs listed in the wrong order (`kz`, equal to `koszulExponent` by
`koszulExponent_eq_kz`). For two parity functions `q, q'` (the rows and the columns of a matrix
unit of the word algebra):

* `kz_add`: `kz(q + q') = kz q + kz q' + XR`, `XR` the mixed terms of the inverted pairs;
* `XR_add_tauR`: `XR + τ = T`, where `τ(L) = ∑_{x before y} q'(x)(q(y) + q'(y))` is the sign of the
  graded identification read in the order `L`, and `T` sums a symmetric function over the pairs
  of `L`, so that `T` depends only on the multiset of `L` (`TR_perm`);
* `tauR_append`, `kz_append`: concatenation;
* `kz_eq_zero_of_sorted`: a list in increasing order has exponent zero.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Koszul

open scoped BigOperators

variable (q q' : ℕ → ZMod 2)

/-- The Koszul exponent of a list of positions. -/
def kz : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => if y < x then q x * q y else 0).sum + kz l

/-- The mixed terms of the inverted pairs. -/
def XR : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => if y < x then q x * q' y + q' x * q y else 0).sum + XR l

/-- The term `q'(x) (q(y) + q'(y))` of a pair listed as `x` before `y`. -/
def gPair (x y : ℕ) : ZMod 2 := q' x * (q y + q' y)

/-- The sign exponent of the graded identification read in the order of the list. -/
def tauR : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => gPair q q' x y).sum + tauR l

/-- The symmetric term of a pair: `gPair` in increasing order. -/
def hPair (x y : ℕ) : ZMod 2 := if y < x then gPair q q' y x else gPair q q' x y

/-- The sum of the symmetric term over the pairs of a list. -/
def TR : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => hPair q q' x y).sum + TR l

/-- The pair sign exponent is symmetric. -/
theorem hPair_comm (x y : ℕ) : hPair q q' x y = hPair q q' y x := by
  unfold hPair
  rcases lt_trichotomy x y with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · rfl
  · simp [h, not_lt.mpr h.le]

private theorem pair_bits : ∀ a b c d : ZMod 2,
    a * d + c * b + c * (b + d) = d * (a + c) := by decide

/-- The Koszul exponent of a sum of parities is the sum of the Koszul exponents plus the cross
    exponent `XR`. -/
theorem kz_add (l : List ℕ) : kz (q + q') l = kz q l + kz q' l + XR q q' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [kz, XR, ih]
    have : (l.map fun y => if y < x then (q + q') x * (q + q') y else 0).sum =
        (l.map fun y => if y < x then q x * q y else 0).sum +
          (l.map fun y => if y < x then q' x * q' y else 0).sum +
          (l.map fun y => if y < x then q x * q' y + q' x * q y else 0).sum := by
      rw [← List.sum_map_add, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      split_ifs
      · simp only [Pi.add_apply]; ring
      · ring
    rw [this]
    ring

/-- The cross and tau exponents sum to the total exponent. -/
theorem XR_add_tauR (l : List ℕ) : XR q q' l + tauR q q' l = TR q q' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [XR, tauR, TR]
    rw [← ih]
    have : (l.map fun y => if y < x then q x * q' y + q' x * q y else 0).sum +
        (l.map fun y => gPair q q' x y).sum = (l.map fun y => hPair q q' x y).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      unfold hPair gPair
      split_ifs
      · exact pair_bits _ _ _ _
      · simp
    rw [← this]
    ring

/-- The total exponent is invariant under permutations. -/
theorem TR_perm {l l' : List ℕ} (p : l.Perm l') : TR q q' l = TR q q' l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [TR, ih, (List.Perm.map _ ‹_›).sum_eq]
  | swap x y l =>
    simp only [TR, List.map_cons, List.sum_cons]
    rw [hPair_comm q q' x y]
    ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The tau exponent of a concatenation is the sum of the tau exponents of the parts plus the
    product of the `q'`-parity of the first part with the total parity of the second. -/
theorem tauR_append (l₁ l₂ : List ℕ) :
    tauR q q' (l₁ ++ l₂) = tauR q q' l₁ + tauR q q' l₂ +
      (l₁.map q').sum * (l₂.map fun y => q y + q' y).sum := by
  induction l₁ with
  | nil => simp [tauR]
  | cons x l ih =>
    simp only [List.cons_append, tauR, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]
    have : (l₂.map fun y => gPair q q' x y).sum = q' x * (l₂.map fun y => q y + q' y).sum := by
      rw [← List.sum_map_mul_left]
      rfl
    rw [this]
    ring

/-- The cross terms of a concatenation. -/
def crossR (l₁ l₂ : List ℕ) : ZMod 2 :=
  (l₁.map fun x => (l₂.map fun y => if y < x then q x * q y else 0).sum).sum

/-- The Koszul exponent of a concatenation is the sum of the Koszul exponents of the parts plus the
    cross exponent `crossR`. -/
theorem kz_append (l₁ l₂ : List ℕ) : kz q (l₁ ++ l₂) = kz q l₁ + kz q l₂ + crossR q l₁ l₂ := by
  induction l₁ with
  | nil => simp [kz, crossR]
  | cons x l ih =>
    simp only [List.cons_append, kz, List.map_append, List.sum_append, ih, crossR,
      List.map_cons, List.sum_cons]
    ring

/-- The Koszul exponent of an increasing list is zero. -/
theorem kz_eq_zero_of_sorted {l : List ℕ} (h : l.Pairwise (· < ·)) : kz q l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [kz, ih h.2, add_zero]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    simp [not_lt.mpr (h.1 y hy).le]

end Koszul

open Koszul

variable {S : SiteAlphabet}

/-- `koszulExponent` is the list exponent `kz` of the parities. -/
theorem koszulExponent_eq_kz {word : List (Fin S.types)} (x : Assignment word) :
    ∀ order : List ℕ, koszulExponent x order = kz (parityAt x) order
  | [] => by simp [koszulExponent, kz]
  | p :: l => by
    have ih := koszulExponent_eq_kz x l
    unfold koszulExponent at ih ⊢
    change ∑ a : Fin (l.length + 1), ∑ b : Fin (l.length + 1),
      (if a < b ∧ (p :: l)[b] < (p :: l)[a] then
        parityAt x (p :: l)[a] * parityAt x (p :: l)[b] else 0) = _
    simp only [Fin.sum_univ_succ, false_and, ↓reduceIte, Fin.succ_pos,
      true_and, Fin.succ_lt_succ_iff, Fin.not_lt_zero, zero_add]
    simp only [Fin.getElem_fin, Fin.val_succ, Fin.val_zero, List.getElem_cons_succ,
      List.getElem_cons_zero] at ih ⊢
    rw [ih, kz]
    congr 1
    exact Fin.sum_univ_fun_getElem l fun y => if y < p then parityAt x p * parityAt x y else 0

end SymPlGH.Evaluation.Odd.Overlap
