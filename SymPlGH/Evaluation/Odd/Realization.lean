module

public import SymPlGH.Evaluation.Frames.Numerical
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Finite type through a fixed compression (Theorem 15.22, the collection of the record)

Theorem 15.22 and Section 13 (finite type at a fixed boundary).

If every member of a set of matrices is a scalar multiple of a fixed compression `ι^* t ι'` of a
member `t` of a set with finitely many projective rays, the set has finitely many projective rays
(`rays_finite_of_compression`). This is the step from the typed actual class of the palette to the
tensors of the record datum read on fixed isometric charts of its letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames

variable {m n X Y : Type} [Fintype X] [Fintype Y]

/-- **Finite type through a fixed compression.** -/
theorem rays_finite_of_compression (ι : Matrix X m ℂ) (ι' : Matrix Y n ℂ) {T : Set (Matrix X Y ℂ)}
    (finite : (projectiveRay ℂ '' T).Finite) {S : Set (Matrix m n ℂ)}
    (real : ∀ s ∈ S, ∃ t ∈ T, ∃ c : ℂ, s = c • (ιᴴ * t * ι')) :
    (projectiveRay ℂ '' S).Finite := by
  let L : Matrix X Y ℂ →ₗ[ℂ] Matrix m n ℂ :=
    { toFun := fun t => ιᴴ * t * ι'
      map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  apply ((finite_rays_image L finite).union (Set.finite_singleton (projectiveRay ℂ (0 : Matrix m n ℂ)))).subset
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨t, ht, c, rfl⟩ := real s hs
  by_cases hc : c = 0
  · right; simp [hc]
  · left
    refine ⟨L t, ⟨t, ht, rfl⟩, ?_⟩
    simp only [projectiveRay]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) _).symm

end SymPlGH.Evaluation.Odd
