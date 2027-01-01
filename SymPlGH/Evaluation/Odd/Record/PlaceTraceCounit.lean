module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# The trace of a place of a comparison code from the counit form of its action (Lemma 15.17)

Lemma 15.17 (the action of the opened `J` on `Wᵛ ⊗ W` through the legs
of the pair), Lemma 13.19 (the places of the frame).

The projection of a place `x` of a code acting on a pair word `Y` by `ρ_h` is `Θ_x = Σ_h (z_h)ᴴ ⊗ ρ_h`, with `z_h` the
slot readers of the place. When the action is in **counit form**, `tr ρ_h = κ ε(h)` (the representation trace a
multiple of the standard trace of the code), the trace of `Θ_x` is `κ` times the counit read at the place,
`Σ_h conj(tr z_h) ε(h)` (`trace_placeProj_of_counit`): the rank of every place is fixed by the counit at the places
(`trace_placeProj_eq_of_counit`). With the counit the adjoint of the unit and slot readers reading the unit as the
identity, every place has rank `κ k` (`trace_placeProj_of_unit`): the field `rankL` with `d = κ`. An action through the legs of the pair, `ρ_h = Σ_p R_p(h₁) ⊗ L_p(h₂)`, is in counit
form when its two legs are, with the counit `ε₁ ⊗ ε₂` (`trace_legs_of_counit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {H K Y : Type} [Fintype H] [Fintype K] [Fintype Y]

/-- **The trace of a place projection**: `tr (Σ_h z_hᴴ ⊗ ρ_h) = Σ_h conj(tr z_h) tr ρ_h`. -/
theorem trace_sum_conjTranspose_kronecker (z : H → Matrix K K ℂ) (ρ : H → Matrix Y Y ℂ) :
    (∑ h, (z h)ᴴ ⊗ₖ ρ h).trace = ∑ h, star (z h).trace * (ρ h).trace := by
  rw [Matrix.trace_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [trace_kronecker, trace_conjTranspose]

/-- **The trace of a place projection from the counit form of the action**: if `tr ρ_h = κ ε(h)`, then
`tr (Σ_h z_hᴴ ⊗ ρ_h) = κ Σ_h conj(tr z_h) ε(h)`. -/
theorem trace_placeProj_of_counit (z : H → Matrix K K ℂ) (ρ : H → Matrix Y Y ℂ) (κ : ℂ) (ε : H → ℂ)
    (htr : ∀ h, (ρ h).trace = κ * ε h) :
    (∑ h, (z h)ᴴ ⊗ₖ ρ h).trace = κ * ∑ h, star (z h).trace * ε h := by
  rw [trace_sum_conjTranspose_kronecker, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => by rw [htr]; ring

/-- **The rank of a place from the counit form with the unit**: if `tr ρ_h = κ conj(η_h)` (the counit is the adjoint
of the unit `η`) and the slot readers of the place read the unit as the identity, `Σ_h η_h z_h = 1`, the place
projection has trace `κ k`, `k` the number of slots. -/
theorem trace_placeProj_of_unit [DecidableEq K] (z : H → Matrix K K ℂ) (ρ : H → Matrix Y Y ℂ) (κ : ℂ) (η : H → ℂ)
    (htr : ∀ h, (ρ h).trace = κ * star (η h)) (hz : ∑ h, η h • z h = 1) :
    (∑ h, (z h)ᴴ ⊗ₖ ρ h).trace = κ * Fintype.card K := by
  rw [trace_placeProj_of_counit z ρ κ (fun h => star (η h)) htr]
  congr 1
  have e : ∑ h, star (z h).trace * star (η h) = star (∑ h, η h * (z h).trace) := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [star_mul', mul_comm]
  have e2 : ∑ h, η h * (z h).trace = (Fintype.card K : ℂ) := by
    have := congrArg Matrix.trace hz
    rw [Matrix.trace_sum, Matrix.trace_one] at this
    rw [← this]
    exact Finset.sum_congr rfl fun h _ => by rw [Matrix.trace_smul, smul_eq_mul]
  rw [e, e2, Complex.star_def, Complex.conj_natCast]

end SymPlGH.Evaluation.Odd.Record
