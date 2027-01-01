module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Basis.VectorSpace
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
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Linear maps prescribed on a family with fewer relations

Section 15 (the fibre `ω` is a functor on the verification category, whose arrows are linear spans of
diagrams).

Let `v : ι → V` and `w : ι → N` be families of vectors over a field. If every linear relation among
the `v i` is a relation among the `w i`, there is a linear map `φ : V → N` with `φ (v i) = w i`
(`exists_linearMap_of_relations`): it is the induced map on the span of the `v i`, composed with a
projection onto that span.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra

open Finsupp

/-- **A linear map prescribed on a family**: if every linear relation `∑ z_i v_i = 0` gives
`∑ z_i w_i = 0`, some linear map sends each `v i` to `w i`. -/
theorem exists_linearMap_of_relations {K ι V N : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup N] [Module K N] (v : ι → V) (w : ι → N)
    (h : ∀ (s : Finset ι) (z : ι → K), ∑ i ∈ s, z i • v i = 0 → ∑ i ∈ s, z i • w i = 0) :
    ∃ φ : V →ₗ[K] N, ∀ i, φ (v i) = w i := by
  set Lv := linearCombination K v
  set Lw := linearCombination K w
  have hle : LinearMap.ker Lv ≤ LinearMap.ker Lw := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    have h1 := h c.support c
    simp only [Lv, Lw, linearCombination_apply, Finsupp.sum] at hc ⊢
    exact h1 hc
  let φ₀ : LinearMap.range Lv →ₗ[K] N :=
    (LinearMap.ker Lv).liftQ Lw hle ∘ₗ (Lv.quotKerEquivRange).symm.toLinearMap
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range Lv)
  refine ⟨φ₀ ∘ₗ Submodule.projectionOnto _ _ hC, fun i => ?_⟩
  have hmem : v i ∈ LinearMap.range Lv := ⟨Finsupp.single i 1, by simp [Lv]⟩
  rw [LinearMap.comp_apply, show v i = ((⟨v i, hmem⟩ : LinearMap.range Lv) : V) from rfl,
    Submodule.projectionOnto_apply_left hC ⟨v i, hmem⟩]
  have hq : (Lv.quotKerEquivRange).symm ⟨v i, hmem⟩ =
      Submodule.Quotient.mk (Finsupp.single i (1 : K)) := by
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    simp [Lv]
  simp only [φ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hq, Submodule.liftQ_apply]
  simp [Lw]

end SymPlGH.Algebra
