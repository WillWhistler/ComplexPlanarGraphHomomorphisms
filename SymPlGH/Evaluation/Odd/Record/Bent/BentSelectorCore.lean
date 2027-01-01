module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The centre selector on a pinned factor, in matrices (Lemma 15.17)

See Lemma 15.17.

Let `D₃ = (Σ_x a_x ⊗ α_x)(Σ_y b_y ⊗ β_y)(Σ_h j_h ⊗ σ_h)` be an old three-place product and `C = Σ_z z_z ⊗ ζ_z` a place
cut with `D₃ C = (G ⊗ 1) D₃`. If `c` commutes with `G` and with the products `a_x b_y`, the pinned factor
`X = Σ (a_x b_y (c j_h)) ⊗ (α_x β_y σ_h)′`, read on a matching `′` of the second coordinates, satisfies
`X C′ = (G ⊗ 1) X` (`BentSelector.pinned_selector`): `X = ((c ⊗ 1) D₃)′`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentSelector

open Matrix
open scoped Kronecker

variable {Rg W W' A1 A2 HJ HZ : Type} [Fintype Rg] [DecidableEq Rg] [Fintype W] [DecidableEq W] [Fintype W']
  [DecidableEq W'] [Fintype A1] [Fintype A2] [Fintype HJ] [Fintype HZ]

/-- `M ⊗ N.submatrix e e` is `(M ⊗ N)` reindexed by `id × e`. -/
theorem kron_submatrix (e : W' ≃ W) (M : Matrix Rg Rg ℂ) (N : Matrix W W ℂ) :
    M ⊗ₖ N.submatrix e e = (M ⊗ₖ N).submatrix ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

/-- Reindexing commutes with finite sums. -/
theorem sum_submatrix {ι : Type} [Fintype ι] (f : ι → Matrix (Rg × W) (Rg × W) ℂ) (e : W' ≃ W) :
    (∑ i, f i).submatrix ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) =
      ∑ i, (f i).submatrix ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) := by
  ext p q
  simp [Matrix.sum_apply]

/-- Expanding a sum of three families of Kronecker products. -/
theorem triple_sum (aF : A1 → Matrix Rg Rg ℂ) (sL : A1 → Matrix W W ℂ) (bF : A2 → Matrix Rg Rg ℂ)
    (sR : A2 → Matrix W W ℂ) (jF : HJ → Matrix Rg Rg ℂ) (sJ : HJ → Matrix W W ℂ) :
    (∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h) =
      ∑ t : (A1 × A2) × HJ, (aF t.1.1 * bF t.1.2 * jF t.2) ⊗ₖ (sL t.1.1 * sR t.1.2 * sJ t.2) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- **The centre selector on a pinned factor** (Lemma 15.17). -/
theorem pinned_selector (e : W' ≃ W) (aF : A1 → Matrix Rg Rg ℂ) (sL : A1 → Matrix W W ℂ)
    (bF : A2 → Matrix Rg Rg ℂ) (sR : A2 → Matrix W W ℂ) (jF : HJ → Matrix Rg Rg ℂ) (sJ : HJ → Matrix W W ℂ)
    (zF : HZ → Matrix Rg Rg ℂ) (sZ : HZ → Matrix W W ℂ) (c G : Matrix Rg Rg ℂ)
    (hca : ∀ x y, c * (aF x * bF y) = (aF x * bF y) * c) (hcG : c * G = G * c)
    (hsel : (∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h) * (∑ z, zF z ⊗ₖ sZ z) =
      (G ⊗ₖ (1 : Matrix W W ℂ)) * ((∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h))) :
    (∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
        (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e) * (∑ z, zF z ⊗ₖ (sZ z).submatrix e e) =
      (G ⊗ₖ (1 : Matrix W' W' ℂ)) * ∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
        (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e := by
  have hX : (∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
      (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e) = ((c ⊗ₖ (1 : Matrix W W ℂ)) *
        ((∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h))).submatrix
        ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) := by
    rw [triple_sum, Finset.mul_sum, sum_submatrix]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : (aF t.1.1 * bF t.1.2) * (c * jF t.2) = c * (aF t.1.1 * bF t.1.2 * jF t.2) := by
      rw [← Matrix.mul_assoc, ← hca]
      exact Matrix.mul_assoc _ _ _
    rw [kron_submatrix, ← Matrix.mul_kronecker_mul, Matrix.one_mul, h1]
  have hC : (∑ z, zF z ⊗ₖ (sZ z).submatrix e e) = (∑ z, zF z ⊗ₖ sZ z).submatrix
      ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) := by
    rw [sum_submatrix]
    exact Finset.sum_congr rfl fun z _ => kron_submatrix e _ _
  have hG : (G ⊗ₖ (1 : Matrix W' W' ℂ)) = (G ⊗ₖ (1 : Matrix W W ℂ)).submatrix
      ((Equiv.refl Rg).prodCongr e) ((Equiv.refl Rg).prodCongr e) := by
    rw [← kron_submatrix, Matrix.submatrix_one_equiv]
  have key : (c ⊗ₖ (1 : Matrix W W ℂ)) * ((∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h)) *
      (∑ z, zF z ⊗ₖ sZ z) = (G ⊗ₖ (1 : Matrix W W ℂ)) * ((c ⊗ₖ (1 : Matrix W W ℂ)) *
        ((∑ x, aF x ⊗ₖ sL x) * (∑ y, bF y ⊗ₖ sR y) * (∑ h, jF h ⊗ₖ sJ h))) := by
    rw [Matrix.mul_assoc (c ⊗ₖ (1 : Matrix W W ℂ)), hsel, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (G ⊗ₖ (1 : Matrix W W ℂ)), ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hcG]
  rw [hX, hC, hG, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, key]

/-- **The pinned selector with the factors given in another spelling.** -/
theorem pinned_selector_of_eq (e : W' ≃ W) (aF aF' : A1 → Matrix Rg Rg ℂ) (sL : A1 → Matrix W W ℂ)
    (bF bF' : A2 → Matrix Rg Rg ℂ) (sR : A2 → Matrix W W ℂ) (jF jF' : HJ → Matrix Rg Rg ℂ) (sJ : HJ → Matrix W W ℂ)
    (zF zF' : HZ → Matrix Rg Rg ℂ) (sZ : HZ → Matrix W W ℂ) (c G : Matrix Rg Rg ℂ)
    (ha : ∀ x, aF x = aF' x) (hb : ∀ y, bF y = bF' y) (hj : ∀ h, jF h = jF' h) (hz : ∀ z, zF z = zF' z)
    (hca : ∀ x y, c * (aF x * bF y) = (aF x * bF y) * c) (hcG : c * G = G * c)
    (hsel : (∑ x, aF' x ⊗ₖ sL x) * (∑ y, bF' y ⊗ₖ sR y) * (∑ h, jF' h ⊗ₖ sJ h) * (∑ z, zF' z ⊗ₖ sZ z) =
      (G ⊗ₖ (1 : Matrix W W ℂ)) * ((∑ x, aF' x ⊗ₖ sL x) * (∑ y, bF' y ⊗ₖ sR y) * (∑ h, jF' h ⊗ₖ sJ h))) :
    (∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
        (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e) * (∑ z, zF z ⊗ₖ (sZ z).submatrix e e) =
      (G ⊗ₖ (1 : Matrix W' W' ℂ)) * ∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
        (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e := by
  obtain rfl : aF = aF' := funext ha
  obtain rfl : bF = bF' := funext hb
  obtain rfl : jF = jF' := funext hj
  obtain rfl : zF = zF' := funext hz
  exact pinned_selector e aF sL bF sR jF sJ zF sZ c G hca hcG hsel

/-- **A pinned factor with a vanishing family is selected by `0`.** -/
theorem pinned_zero (e : W' ≃ W) (aF : A1 → Matrix Rg Rg ℂ) (sL : A1 → Matrix W W ℂ)
    (bF : A2 → Matrix Rg Rg ℂ) (sR : A2 → Matrix W W ℂ) (jF : HJ → Matrix Rg Rg ℂ) (sJ : HJ → Matrix W W ℂ)
    (zF : HZ → Matrix Rg Rg ℂ) (sZ : HZ → Matrix W W ℂ) (c : Matrix Rg Rg ℂ)
    (h0 : (∀ x, aF x = 0) ∨ (∀ y, bF y = 0) ∨ (∀ h, jF h = 0) ∨ ∀ z, zF z = 0) :
    (∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) * (c * jF t.2)) ⊗ₖ
        (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e) * (∑ z, zF z ⊗ₖ (sZ z).submatrix e e) =
      ((0 : Matrix Rg Rg ℂ) ⊗ₖ (1 : Matrix W' W' ℂ)) * ∑ t : (A1 × A2) × HJ, ((aF t.1.1 * bF t.1.2) *
        (c * jF t.2)) ⊗ₖ (sL t.1.1 * sR t.1.2 * sJ t.2).submatrix e e := by
  rw [Matrix.zero_kronecker, Matrix.zero_mul]
  rcases h0 with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]

end BentSelector

end SymPlGH.Evaluation.Odd.Record
