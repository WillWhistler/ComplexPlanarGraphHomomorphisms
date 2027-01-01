module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
# A cable passing a map, read on other coordinates (Section 15)

See Section 15.

* `cable_pass_read`: if a cable `M` carries `σ` to a cable `O`, `M (1 ⊗ σ) = (σ ⊗ 1) O`, then `M` and `O` read through
  equivalences of the coordinates carry the reading of `σ` through the same equivalences.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {K A B L A' B' L' : Type} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype L] [DecidableEq L] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype L'] [DecidableEq L']

/-- **A cable carrying a map, read through equivalences of the coordinates, carries the read map.** -/
theorem cable_pass_read (eA : A' ≃ A) (eB : B' ≃ B) (eL : L' ≃ L) (Mo : Matrix ((K × A) × L) (L × (K × A)) ℂ)
    (Oo : Matrix ((K × B) × L) (L × (K × B)) ℂ) (σ : Matrix (K × A) (K × B) ℂ)
    (h : Mo * ((1 : Matrix L L ℂ) ⊗ₖ σ) = (σ ⊗ₖ (1 : Matrix L L ℂ)) * Oo)
    (n : Matrix (K × A') (K × B') ℂ) (hn : n = σ.submatrix (Prod.map id eA) (Prod.map id eB)) :
    Mo.submatrix (Prod.map (Prod.map id eA) eL) (Prod.map eL (Prod.map id eA)) * ((1 : Matrix L' L' ℂ) ⊗ₖ n) =
      (n ⊗ₖ (1 : Matrix L' L' ℂ)) * Oo.submatrix (Prod.map (Prod.map id eB) eL) (Prod.map eL (Prod.map id eB)) := by
  subst hn
  have e1 : (1 : Matrix L' L' ℂ) ⊗ₖ σ.submatrix (Prod.map id eA) (Prod.map id eB) =
      ((1 : Matrix L L ℂ) ⊗ₖ σ).submatrix (eL.prodCongr ((Equiv.refl K).prodCongr eA))
        (eL.prodCongr ((Equiv.refl K).prodCongr eB)) := by
    ext ⟨l, k, a⟩ ⟨l', k', b⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eL.injective.eq_iff]
  have e2 : σ.submatrix (Prod.map id eA) (Prod.map id eB) ⊗ₖ (1 : Matrix L' L' ℂ) =
      (σ ⊗ₖ (1 : Matrix L L ℂ)).submatrix (((Equiv.refl K).prodCongr eA).prodCongr eL)
        (((Equiv.refl K).prodCongr eB).prodCongr eL) := by
    ext ⟨⟨k, a⟩, l⟩ ⟨⟨k', b⟩, l'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eL.injective.eq_iff]
  have m1 : Mo.submatrix (Prod.map (Prod.map id eA) eL) (Prod.map eL (Prod.map id eA)) =
      Mo.submatrix (((Equiv.refl K).prodCongr eA).prodCongr eL) (eL.prodCongr ((Equiv.refl K).prodCongr eA)) := rfl
  have m2 : Oo.submatrix (Prod.map (Prod.map id eB) eL) (Prod.map eL (Prod.map id eB)) =
      Oo.submatrix (((Equiv.refl K).prodCongr eB).prodCongr eL) (eL.prodCongr ((Equiv.refl K).prodCongr eB)) := rfl
  rw [e1, e2, m1, m2, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end SymPlGH.Evaluation.Odd.Codes
