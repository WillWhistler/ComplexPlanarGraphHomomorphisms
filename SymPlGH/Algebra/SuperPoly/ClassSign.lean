module

public import SymPlGH.Algebra.SuperPoly.SortedProducts
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Class-even permutations and the class characters

Lemma 15.24 (the invariants of the alternating group of each class, and the splitting by the two cosets).

A permutation preserving a class sequence is class-even (`ClassEvenG`, even on each class) exactly when
its number of inversions inside each class is even (`classEvenG_iff`): the sign of a permutation of the
positions of one class is `(-1)` to its inversions, through the increasing enumeration of the class.
For a monotone class sequence the character `sgn^ε` is `(-1)^{Σ_c ε_c inv_c}` (`invSum_eq_classInv`), so the
characters sum to `2^{|C|}` on the class-even permutations and to zero elsewhere (`sum_classSign`); hence
a tensor invariant under the class-even permutations is a multiple of the sum of its isotypic parts
(`sum_isoProj_of_invariant`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

variable {C : Type} [Fintype C] [LinearOrder C]

/-- A permutation preserving a class sequence and even on every class. -/
def ClassEvenG {n : ℕ} (col : Fin n → C) (σ : Perm (Fin n)) : Prop :=
  ∃ h : ∀ i, col (σ i) = col i,
    ∀ c, Perm.sign (σ.subtypePerm (p := fun i => col i = c) fun i => by rw [h i]) = 1

/-- The number of inversions of a permutation inside a class, modulo 2. -/
def classInv {n : ℕ} (col : Fin n → C) (ρ : Perm (Fin n)) (c : C) : ZMod 2 :=
  ∑ a, ∑ b, if col a = c ∧ col b = c ∧ a < b ∧ ρ b < ρ a then 1 else 0

/-- **The sign of a permutation of one class is `(-1)` to its inversions in the class.** -/
theorem sign_subtypePerm_eq {n : ℕ} (col : Fin n → C) (ρ : Perm (Fin n))
    (hρ : ∀ i, col (ρ i) = col i) (c : C) :
    (((Perm.sign (ρ.subtypePerm (p := fun i => col i = c) fun i => by rw [hρ i]) : ℤˣ) : ℤ) : ℂ) =
      bitSign (classInv col ρ c) := by
  classical
  set α := {i // col i = c}
  set ρc : Perm α := ρ.subtypePerm (p := fun i => col i = c) fun i => by rw [hρ i]
  set e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq α rfl
  set g : Perm (Fin (Fintype.card α)) := (e.toEquiv.trans ρc).trans e.symm.toEquiv
  have hsign : Perm.sign ρc = Perm.sign g :=
    Perm.sign_eq_sign_of_equiv ρc g e.symm.toEquiv fun x => by simp [g]
  rw [hsign, Perm.sign_eq_prod_prod_Ioi]
  push_cast
  have hg : ∀ i j, g i < g j ↔ ρ (e i).1 < ρ (e j).1 := by
    intro i j
    show e.symm (ρc (e i)) < e.symm (ρc (e j)) ↔ _
    rw [OrderIso.lt_iff_lt]
    rfl
  simp only [hg]
  -- reindex the pairs of `Fin k` by the pairs of positions of the class
  have h1 : (∏ i, ∏ j ∈ Finset.Ioi i, ((if ρ (e i).1 < ρ (e j).1 then (1 : ℤˣ) else -1 : ℤˣ) : ℂ)) =
      ∏ a : α, ∏ b : α, if a < b then ((if ρ a.1 < ρ b.1 then (1 : ℤˣ) else -1 : ℤˣ) : ℂ) else 1 := by
    rw [← e.toEquiv.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← e.toEquiv.prod_comp, Finset.prod_ite, Finset.prod_const_one, mul_one]
    refine Finset.prod_bij (fun j _ => j) (fun j hj => ?_) (fun _ _ _ _ h => h) (fun j hj => ?_)
      (fun j _ => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.coe_fn_toEquiv]
      rw [Finset.mem_Ioi] at hj
      exact e.lt_iff_lt.mpr hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.coe_fn_toEquiv] at hj
      exact ⟨j, Finset.mem_Ioi.mpr (e.lt_iff_lt.mp hj), rfl⟩
  rw [h1]
  have h2 : ∀ a b : α, (if a < b then ((if ρ a.1 < ρ b.1 then (1 : ℤˣ) else -1 : ℤˣ) : ℂ) else 1) =
      bitSign (if a.1 < b.1 ∧ ρ b.1 < ρ a.1 then 1 else 0) := by
    intro a b
    by_cases hab : a < b
    · have hab' : a.1 < b.1 := hab
      have hne : ρ a.1 ≠ ρ b.1 := fun h => (ne_of_lt hab) (Subtype.ext (ρ.injective h))
      by_cases h : ρ a.1 < ρ b.1
      · simp [hab, hab', h, not_lt.mpr h.le]
      · have h' : ρ b.1 < ρ a.1 := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
        simp [hab, hab', h, h']
    · have hab' : ¬ a.1 < b.1 := hab
      simp [hab, hab']
  simp only [h2, ← bitSign_sum]
  congr 1
  unfold classInv
  have hs : ∀ (F : Fin n → ZMod 2), (∑ a : α, F a.1) = ∑ a, if col a = c then F a else 0 := by
    intro F
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter fun a => col a = c)
      (p := fun a => col a = c) (by simp)]
  have hsub : ∀ G : Fin n → Fin n → ZMod 2, (∑ a : α, ∑ b : α, G a.1 b.1) =
      ∑ a, ∑ b, if col a = c ∧ col b = c then G a b else 0 := by
    intro G
    rw [hs (fun a => ∑ b : α, G a b.1)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hs (fun b => G a b)]
    by_cases ha : col a = c
    · simp only [ha, ite_true, true_and]
    · simp only [ha, ite_false, false_and]
      exact (Finset.sum_eq_zero fun b _ => rfl).symm
  refine (hsub fun a b => if a < b ∧ ρ b < ρ a then 1 else 0).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : col a = c ∧ col b = c
  · simp only [h1, and_self, ite_true, true_and]
  · simp only [h1, ite_false]
    rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ h1]

/-- The sign map `ZMod 2 → ℂ` is injective. -/
theorem bitSign_injective {a b : ZMod 2} (h : bitSign a = bitSign b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    first | rfl | (norm_num at h)

/-- An integer unit is `1` exactly when its complex value is `1`. -/
theorem units_eq_one_iff (u : ℤˣ) : u = 1 ↔ ((u : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> subst h
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; norm_num at h

/-- **Class-even permutations are those with an even number of inversions in each class.** -/
theorem classEvenG_iff {n : ℕ} {col : Fin n → C} {ρ : Perm (Fin n)} (hρ : ∀ i, col (ρ i) = col i) :
    ClassEvenG col ρ ↔ ∀ c, classInv col ρ c = 0 := by
  constructor
  · rintro ⟨h, hs⟩ c
    have := sign_subtypePerm_eq col ρ hρ c
    rw [hs c] at this
    exact bitSign_injective (by rw [← this]; simp)
  · intro hc
    refine ⟨hρ, fun c => ?_⟩
    rw [units_eq_one_iff, sign_subtypePerm_eq col ρ hρ c, hc c, bitSign_zero]

/-- For a monotone class sequence the Koszul exponent of the class signs counts the inversions in each
class. -/
theorem invSum_eq_classInv {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {ρ : Perm (Fin n)}
    (hρ : ∀ i, col (ρ i) = col i) (ε : C → ZMod 2) :
    invSum ρ (fun a => ε (col a)) = ∑ c, ε c * classInv col ρ c := by
  calc invSum ρ (fun a => ε (col a))
      = ∑ a, ∑ b, ∑ c, ε c * (if col a = c ∧ col b = c ∧ a < b ∧ ρ b < ρ a then 1 else 0) := by
        unfold invSum
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases h : a < b ∧ ρ b < ρ a
        · have hab := col_eq_of_inv hmono hρ h.1 h.2
          rw [Finset.sum_eq_single (col a)]
          · simp [h, hab, zmod2_mul_self]
          · intro c _ hc; simp [Ne.symm hc]
          · simp
        · simp [h]
    _ = ∑ c, ε c * classInv col ρ c := by
        unfold classInv
        simp only [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm

open Classical in
/-- **The characters sum to `2^{|C|}` on the class-even permutations and to zero elsewhere.** -/
theorem sum_classSign {n : ℕ} {col : Fin n → C} (hmono : Monotone col) {ρ : Perm (Fin n)}
    (hρ : ∀ i, col (ρ i) = col i) :
    ∑ ε : C → ZMod 2, classSign ε col ρ = if ClassEvenG col ρ then (2 : ℂ) ^ Fintype.card C else 0 := by
  classical
  simp only [classSign, invSum_eq_classInv hmono hρ, bitSign_sum]
  rw [← Fintype.prod_sum (fun c (x : ZMod 2) => bitSign (x * classInv col ρ c))]
  have e : ∀ c, (∑ x : ZMod 2, bitSign (x * classInv col ρ c)) =
      if classInv col ρ c = 0 then 2 else 0 := by
    intro c
    have h2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [h2, Finset.sum_pair (by decide)]
    rcases zmod2_cases (classInv col ρ c) with h | h <;> simp only [h] <;> norm_num
  simp only [e, Finset.prod_ite_zero, Finset.mem_univ, true_implies, Finset.prod_const,
    Finset.card_univ, classEvenG_iff hρ]

open Classical in
/-- **An invariant of the class-even permutations is a multiple of the sum of its isotypic parts.** -/
theorem sum_isoProj_of_invariant {W : Type} [Fintype W] [DecidableEq W] (p : W → ZMod 2) {n : ℕ}
    {col : Fin n → C} (hmono : Monotone col) {z : (Fin n → W) → ℂ}
    (hz : ∀ g, ClassEvenG col g → permVec p g z = z) :
    ∑ ε : C → ZMod 2, isoProj p ε col z =
      (((classPerms col).card : ℂ)⁻¹ * ((2 : ℂ) ^ Fintype.card C *
        ((classPerms col).filter (ClassEvenG col)).card)) • z := by
  classical
  simp only [isoProj_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ ρ ∈ classPerms col, (∑ ε : C → ZMod 2, classSign ε col ρ) • permVec p ρ z =
      (if ClassEvenG col ρ then (2 : ℂ) ^ Fintype.card C else 0) • z := by
    intro ρ hρ
    rw [sum_classSign hmono (mem_classPerms.mp hρ)]
    split_ifs with h
    · rw [hz ρ h]
    · simp
  rw [Finset.sum_congr rfl this, ← Finset.sum_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, smul_smul]
  congr 1
  ring

end SymPlGH.Algebra.SuperPoly
