module

public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Fintype
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Equality tests transported by an exchange action

The equality projection on the first pair is invariant under the
permutations that preserve that pair. Its conjugates therefore
define covariant tests on all pairs, independently of the particular
permutations used to place them.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Equiv
open scoped Classical

variable {I M : Type*} [Monoid M]

/-- Conjugation by a permutation represented as an invertible
operator. -/
def conjugateByPermutation (ρ : Perm I →* M) (σ : Perm I) (a : M) : M :=
  ρ σ * a * ρ σ⁻¹

/-- Conjugation by a permutation is multiplicative. -/
theorem conjugateByPermutation_mul (ρ : Perm I →* M) (σ : Perm I) (a b : M) :
    conjugateByPermutation ρ σ (a * b) =
      conjugateByPermutation ρ σ a * conjugateByPermutation ρ σ b := by
  simp only [conjugateByPermutation, mul_assoc]
  rw [← mul_assoc (ρ σ⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- Conjugation by the identity permutation is the identity. -/
@[simp] theorem conjugateByPermutation_one (ρ : Perm I →* M) (σ : Perm I) :
    conjugateByPermutation ρ σ 1 = 1 := by
  unfold conjugateByPermutation
  rw [mul_one, ← map_mul, mul_inv_cancel, map_one]

/-- Conjugation by a product of permutations is the composite. -/
theorem conjugateByPermutation_comp (ρ : Perm I →* M) (σ τ : Perm I) (a : M) :
    conjugateByPermutation ρ (σ * τ) a =
      conjugateByPermutation ρ σ (conjugateByPermutation ρ τ a) := by
  simp only [conjugateByPermutation, mul_inv_rev, map_mul, mul_assoc]

/-- Conjugation by a commuting permutation fixes the element. -/
theorem conjugateByPermutation_eq_of_commute (ρ : Perm I →* M) (σ : Perm I) {a : M}
    (commute : Commute (ρ σ) a) : conjugateByPermutation ρ σ a = a := by
  rw [conjugateByPermutation, commute.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem exists_perm_place_pair {a b i j : I} (distinct : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Perm I, σ a = i ∧ σ b = j := by
  let s := swap a i
  have ha : s a = i := swap_apply_left _ _
  have hb : s b ≠ i := fun h => distinct (s.injective (ha.trans h.symm))
  let t := swap (s b) j
  have hi : t i = i := swap_apply_of_ne_of_ne hb.symm hij
  exact ⟨t * s, by rw [Perm.mul_apply, ha, hi], swap_apply_left _ _⟩

/-- The equal-position test is the identity. A test at two distinct
positions is the conjugate of the test on the distinguished pair. -/
def transportedPairTest (ρ : Perm I →* M) (E : M) {a b : I} (distinct : a ≠ b)
    (i j : I) : M :=
  if h : i = j then 1 else conjugateByPermutation ρ (exists_perm_place_pair distinct h).choose E

/-- The transported pair test at a repeated index is one. -/
@[simp] theorem transportedPairTest_same (ρ : Perm I →* M) (E : M) {a b : I}
    (distinct : a ≠ b) (i : I) :
    transportedPairTest ρ E distinct i i = 1 := by
  simp [transportedPairTest]

variable (ρ : Perm I →* M) {E : M} {a b : I} (distinct : a ≠ b)
variable (fixesPair : ∀ σ : Perm I,
  (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a) → Commute (ρ σ) E)

include fixesPair in
/-- A test can be read along any placement of the distinguished
ordered pair. -/
theorem transportedPairTest_of_perm (σ : Perm I) :
    transportedPairTest ρ E distinct (σ a) (σ b) = conjugateByPermutation ρ σ E := by
  let h : σ a ≠ σ b := fun e => distinct (σ.injective e)
  rw [transportedPairTest, dite_eq_right h]
  let τ := (exists_perm_place_pair distinct h).choose
  have placed : τ a = σ a ∧ τ b = σ b := (exists_perm_place_pair distinct h).choose_spec
  have fix : (σ⁻¹ * τ) a = a ∧ (σ⁻¹ * τ) b = b := by
    rw [Perm.mul_apply, Perm.mul_apply, placed.1, placed.2]
    exact ⟨σ.symm_apply_apply _, σ.symm_apply_apply _⟩
  change conjugateByPermutation ρ τ E = conjugateByPermutation ρ σ E
  calc
    _ = conjugateByPermutation ρ (σ * (σ⁻¹ * τ)) E := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = _ := by
      rw [conjugateByPermutation_comp, conjugateByPermutation_eq_of_commute ρ _
        (fixesPair (σ⁻¹ * τ) (Or.inl fix))]

include fixesPair in
/-- The transported pair test at the distinguished pair is the base element. -/
theorem transportedPairTest_distinguished :
    transportedPairTest ρ E distinct a b = E := by
  simpa [conjugateByPermutation] using transportedPairTest_of_perm ρ distinct fixesPair 1

include fixesPair in
/-- Transported equality tests are covariant under every coherent
exchange of the ports. -/
theorem transportedPairTest_covariant (σ : Perm I) (i j : I) :
    conjugateByPermutation ρ σ (transportedPairTest ρ E distinct i j) =
      transportedPairTest ρ E distinct (σ i) (σ j) := by
  by_cases eq : i = j
  · subst j
    simp
  obtain ⟨τ, rfl, rfl⟩ := exists_perm_place_pair distinct eq
  rw [transportedPairTest_of_perm ρ distinct fixesPair, ← conjugateByPermutation_comp]
  simp only [← Perm.mul_apply, transportedPairTest_of_perm ρ distinct fixesPair]

include fixesPair in
/-- The transported pair test is symmetric. -/
theorem transportedPairTest_symm (i j : I) :
    transportedPairTest ρ E distinct i j = transportedPairTest ρ E distinct j i := by
  by_cases eq : i = j
  · rw [eq]
  obtain ⟨τ, rfl, rfl⟩ := exists_perm_place_pair distinct eq
  have fixed : conjugateByPermutation ρ (swap a b) E = E :=
    conjugateByPermutation_eq_of_commute ρ _ (fixesPair _ (Or.inr ⟨swap_apply_left _ _, swap_apply_right _ _⟩))
  have reverse := transportedPairTest_of_perm ρ distinct fixesPair (τ * swap a b)
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right,
    conjugateByPermutation_comp, fixed] at reverse
  rw [transportedPairTest_of_perm ρ distinct fixesPair, reverse]

/-- Transported pair tests of an idempotent are idempotent. -/
theorem transportedPairTest_idempotent (idem : E * E = E) (i j : I) :
    transportedPairTest ρ E distinct i j * transportedPairTest ρ E distinct i j =
      transportedPairTest ρ E distinct i j := by
  by_cases eq : i = j
  · subst j
    simp
  rw [transportedPairTest, dite_eq_right eq, ← conjugateByPermutation_mul, idem]

end SymPlGH.CopyPartition
