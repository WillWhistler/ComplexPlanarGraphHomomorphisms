module

public import SymPlGH.Algebra.SuperPoly.Interface
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# Koszul signs of permutations and reordering of supercommuting products

For a permutation `σ` of `Fin n` and degrees `d : Fin n → ZMod 2`, the Koszul exponent
`invSum σ d = ∑_{a < b, σ b < σ a} d a d b` is the exponent of the sign acquired by moving the factor at
position `a` to position `σ a`. It is a cocycle (`invSum_mul`). If the elements `g i` of an algebra
pairwise supercommute, `g i g j = (-1)^{d i d j} g j g i`, then the product in the permuted order is the
product in the original order times this sign (`prod_ofFn_perm`).

These are the sign computations of Lemma 15.24.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperPoly

open Equiv

/-- The Koszul exponent of a permutation for degrees of the positions: the sum of `d a * d b` over the
pairs `a < b` whose order `σ` reverses. -/
def invSum {n : ℕ} (σ : Perm (Fin n)) (d : Fin n → ZMod 2) : ZMod 2 :=
  ∑ a, ∑ b, if a < b ∧ σ b < σ a then d a * d b else 0

/-- The sign of the parity `0` is `1`. -/
@[simp] theorem bitSign_zero : bitSign 0 = 1 := by simp [bitSign]

/-- The sign of the parity `1` is `-1`. -/
@[simp] theorem bitSign_one : bitSign 1 = -1 := by
  simp only [bitSign]
  exact ite_eq_right_iff.mpr fun h => absurd h (by decide)

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The parity sign is multiplicative: `bitSign (a + b) = bitSign a * bitSign b`. -/
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [h]

/-- Every parity sign squares to one. -/
theorem bitSign_mul_self (a : ZMod 2) : bitSign a * bitSign a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- A sum over ordered pairs of a symmetric function against a kernel that is antisymmetric modulo 2
and zero on the diagonal vanishes. -/
theorem sum_pairs_eq_zero' {n : ℕ} (h f : Fin n → Fin n → ZMod 2) (hsymm : ∀ a b, f a b = f b a)
    (hdiag : ∀ a, h a a = 0) (hanti : ∀ a b, a ≠ b → h a b + h b a = 0) :
    ∑ a, ∑ b, h a b * f a b = 0 := by
  have split : ∀ a b, h a b * f a b =
      (if a < b then h a b * f a b else 0) + (if b < a then h a b * f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [hab, not_lt.mpr hab.le]
    · simp [hdiag]
    · simp [hab, not_lt.mpr hab.le]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => split a b]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a b => if b < a then h a b * f a b else 0), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ite_true]
    rw [hsymm b a, ← add_mul, hanti a b hab.ne, zero_mul]
  · simp [hab]

/-- **The Koszul cocycle**: moving by `σ` and then by `τ` is moving by `τ * σ`. -/
theorem invSum_mul {n : ℕ} (σ τ : Perm (Fin n)) (d : Fin n → ZMod 2) :
    invSum (τ * σ) d = invSum σ d + invSum τ (fun i => d (σ⁻¹ i)) := by
  set f : Fin n → Fin n → ZMod 2 := fun a b => d a * d b with hf
  have e2 : invSum τ (fun i => d (σ⁻¹ i)) =
      ∑ a, ∑ b, if σ a < σ b ∧ τ (σ b) < τ (σ a) then f a b else 0 := by
    unfold invSum
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp σ]
    simp only [Perm.inv_def, Equiv.symm_apply_apply, hf]
  have e1 : invSum (τ * σ) d =
      ∑ a, ∑ b, if a < b ∧ τ (σ b) < τ (σ a) then f a b else 0 := rfl
  have e0 : invSum σ d = ∑ a, ∑ b, if a < b ∧ σ b < σ a then f a b else 0 := rfl
  have key := sum_pairs_eq_zero'
    (fun a b => (if a < b ∧ τ (σ b) < τ (σ a) then 1 else 0) +
      (if a < b ∧ σ b < σ a then 1 else 0) + (if σ a < σ b ∧ τ (σ b) < τ (σ a) then 1 else 0)) f
    (fun a b => by simp only [hf]; ring) (fun a => by simp)
    (fun a b hab => by
      have hs : σ a ≠ σ b := fun h => hab (σ.injective h)
      have ht : τ (σ a) ≠ τ (σ b) := fun h => hs (τ.injective h)
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hs with h₂ | h₂ <;>
        rcases lt_or_gt_of_ne ht with h₃ | h₃ <;>
        simp [h₁, h₂, h₃, not_lt.mpr h₁.le, not_lt.mpr h₂.le, not_lt.mpr h₃.le, h2])
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul] at key
  rw [e1, e0, e2]
  rw [add_assoc] at key
  rw [eq_neg_of_add_eq_zero_left key, ZMod.neg_eq_self_mod_two]

/-- The identity permutation has Koszul inversion sum zero. -/
theorem invSum_one {n : ℕ} (d : Fin n → ZMod 2) : invSum 1 d = 0 := by
  unfold invSum
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  simp only [Perm.one_apply]
  exact ite_eq_right_iff.mpr fun h => absurd h.2 (lt_asymm h.1)

/-- The Koszul exponent of an adjacent transposition is the product of the two degrees. -/
theorem invSum_swap {n : ℕ} (i : Fin n) (d : Fin (n + 1) → ZMod 2) :
    invSum (swap i.castSucc i.succ) d = d i.castSucc * d i.succ := by
  unfold invSum
  have key : ∀ a b : Fin (n + 1), (a < b ∧ swap i.castSucc i.succ b < swap i.castSucc i.succ a) ↔
      (a = i.castSucc ∧ b = i.succ) := by
    intro a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases i with ⟨i, hi⟩
    simp only [Equiv.swap_apply_def, Fin.castSucc_mk, Fin.succ_mk, Fin.mk.injEq]
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> constructor <;> intro h <;> omega
  rw [Finset.sum_eq_single i.castSucc, Finset.sum_eq_single i.succ]
  · exact ite_eq_left_iff.mpr fun h => absurd ((key _ _).2 ⟨rfl, rfl⟩) h
  · intro b _ hb
    exact ite_eq_right_iff.mpr fun h => absurd ((key _ _).1 h).2 hb
  · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun h => absurd ((key _ _).1 h).1 ha
  · simp

variable {A : Type} [Ring A] [Algebra ℂ A]

/-- Exchanging two adjacent factors of a product. -/
theorem prod_ofFn_swap : ∀ {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 2) → A) (s : ℂ),
    g i.succ * g i.castSucc = s • (g i.castSucc * g i.succ) →
      (List.ofFn fun k => g (swap i.castSucc i.succ k)).prod = s • (List.ofFn g).prod
  | n, ⟨0, hi⟩, g, s, h => by
    have e0 : swap (⟨0, hi⟩ : Fin (n + 1)).castSucc (⟨0, hi⟩ : Fin (n + 1)).succ 0 = 1 := by
      rw [Equiv.swap_apply_def]; simp
    have e1 : swap (⟨0, hi⟩ : Fin (n + 1)).castSucc (⟨0, hi⟩ : Fin (n + 1)).succ 1 = 0 := by
      rw [Equiv.swap_apply_def]; simp
    have e2 : ∀ j : Fin n, swap (⟨0, hi⟩ : Fin (n + 1)).castSucc (⟨0, hi⟩ : Fin (n + 1)).succ
        j.succ.succ = j.succ.succ := by
      intro j; rw [Equiv.swap_apply_def]; simp [Fin.ext_iff]
    have hc : (⟨0, hi⟩ : Fin (n + 1)).castSucc = 0 := rfl
    have hs : (⟨0, hi⟩ : Fin (n + 1)).succ = 1 := rfl
    rw [hc, hs] at h e0 e1 e2
    simp only [List.ofFn_succ, List.prod_cons, Fin.succ_zero_eq_one]
    rw [hc, hs, e0, e1]
    simp only [e2]
    rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]
  | 0, ⟨k + 1, hk⟩, _, _, _ => absurd hk (by omega)
  | n + 1, ⟨k + 1, hk⟩, g, s, h => by
    have ih := prod_ofFn_swap (n := n) ⟨k, by omega⟩ (fun j => g j.succ) s h
    have e0 : swap (⟨k + 1, hk⟩ : Fin (n + 2)).castSucc (⟨k + 1, hk⟩ : Fin (n + 2)).succ 0 = 0 := by
      rw [Equiv.swap_apply_def]; simp [Fin.ext_iff]
    have esucc : ∀ j : Fin (n + 2), swap (⟨k + 1, hk⟩ : Fin (n + 2)).castSucc
        (⟨k + 1, hk⟩ : Fin (n + 2)).succ j.succ =
        (swap (⟨k, by omega⟩ : Fin (n + 1)).castSucc (⟨k, by omega⟩ : Fin (n + 1)).succ j).succ := by
      intro j
      rw [show (⟨k + 1, hk⟩ : Fin (n + 2)).castSucc = (⟨k, by omega⟩ : Fin (n + 1)).castSucc.succ from rfl,
        show (⟨k + 1, hk⟩ : Fin (n + 2)).succ = (⟨k, by omega⟩ : Fin (n + 1)).succ.succ from rfl]
      exact (Fin.succ_injective _).swap_apply _ _ _
    rw [List.ofFn_succ, List.prod_cons, e0]
    simp only [esucc]
    rw [ih, List.ofFn_succ (f := g), List.prod_cons, mul_smul_comm]

/-- **Reordering a product of pairwise supercommuting elements**: the product in the order permuted by
`σ` (the factor at position `a` moved to `σ a`) is the original product times the Koszul sign. -/
theorem prod_ofFn_perm {n : ℕ} (σ : Perm (Fin n)) :
    ∀ (g : Fin n → A) (d : Fin n → ZMod 2),
      (∀ i j, i ≠ j → g i * g j = bitSign (d i * d j) • (g j * g i)) →
        (List.ofFn fun i => g (σ⁻¹ i)).prod = bitSign (invSum σ d) • (List.ofFn g).prod := by
  cases n with
  | zero =>
    intro g d _
    simp [invSum]
  | succ m =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m => swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | mem τ hτ =>
      obtain ⟨i, rfl⟩ := hτ
      intro g d hg
      cases m with
      | zero => exact i.elim0
      | succ m =>
        rw [swap_inv, invSum_swap]
        refine prod_ofFn_swap i g _ ?_
        rw [hg _ _ (Fin.castSucc_lt_succ).ne', mul_comm (d i.succ)]
    | one =>
      intro g d _
      simp [invSum_one]
    | mul σ τ _ _ hσ hτ =>
      intro g d hg
      have h1 := hσ (fun i => g (τ⁻¹ i)) (fun i => d (τ⁻¹ i))
        (fun i j hij => hg _ _ fun h => hij (τ⁻¹.injective h))
      have h2 := hτ g d hg
      simp only [mul_inv_rev, Perm.mul_apply] at h1 ⊢
      rw [h1, h2, smul_smul, ← bitSign_add, invSum_mul τ σ d, add_comm]

/-- The Koszul exponent of a transposition of two positions of equal degree is that degree. -/
theorem invSum_swap_of_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) (d : Fin n → ZMod 2) (hd : d i = d j) :
    invSum (swap i j) d = d i := by
  wlog hlt : i < j generalizing i j
  · rw [swap_comm, this hij.symm hd.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm), hd]
  unfold invSum
  have key : ∀ a b : Fin n, (a < b ∧ swap i j b < swap i j a) ↔
      ((a = i ∧ b = j) ∨ (a = i ∧ i < b ∧ b < j) ∨ (b = j ∧ i < a ∧ a < j)) := by
    intro a b
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [Fin.mk_lt_mk] at hlt
    simp only [Equiv.swap_apply_def, Fin.mk.injEq, Fin.mk_lt_mk]
    split_ifs <;> simp only [Fin.mk_lt_mk] <;> constructor <;> intro h <;> omega
  have hpt : ∀ a b : Fin n, (if a < b ∧ swap i j b < swap i j a then d a * d b else 0) =
      (if a = i ∧ b = j then d i * d j else 0) + (if a = i ∧ i < b ∧ b < j then d i * d b else 0) +
        (if b = j ∧ i < a ∧ a < j then d a * d j else 0) := by
    intro a b
    simp only [key]
    by_cases hA : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hA
      simp
    · by_cases hB : a = i ∧ i < b ∧ b < j
      · obtain ⟨rfl, hB1, hB2⟩ := hB
        simp [hB1, hB2, hB2.ne]
      · by_cases hC : b = j ∧ i < a ∧ a < j
        · obtain ⟨rfl, hC1, hC2⟩ := hC
          simp [hC1, hC2, hC1.ne']
        · simp [hA, hB, hC]
  have SA : (∑ a, ∑ b, if a = i ∧ b = j then d i * d j else 0) = d i * d j := by
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  have SB : (∑ a, ∑ b, if a = i ∧ i < b ∧ b < j then d i * d b else 0) =
      ∑ b, if i < b ∧ b < j then d i * d b else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  have SC : (∑ a, ∑ b, if b = j ∧ i < a ∧ a < j then d a * d j else 0) =
      ∑ a, if i < a ∧ a < j then d a * d j else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  simp only [hpt, Finset.sum_add_distrib]
  rw [SA, SB, SC, ← hd]
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hsq : d i * d i = d i := by rcases zmod2_cases (d i) with h | h <;> rw [h] <;> decide
  have hz : (∑ b, if i < b ∧ b < j then d i * d b else 0) +
      (∑ a, if i < a ∧ a < j then d a * d i else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs
    · linear_combination (d i * d x) * h2
    · simp
  linear_combination hsq + hz

end SymPlGH.Algebra.SuperPoly
