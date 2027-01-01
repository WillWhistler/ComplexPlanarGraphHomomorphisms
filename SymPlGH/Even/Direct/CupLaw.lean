module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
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
# The cup law of the readers of the two orientations of a name

Lemma 13.23 (an actual reader `θ : D ⊗ Y → Y` of a carrier `Y` whose mate on
`Yᵛ` makes the cups of `Y` natural), Lemma 14.34 (a genuine cup intertwines
`Θ_i` with its mate, Lemma 13.23).

For the reader `ρ` of one orientation of a name, the reader `ρ'` of the other orientation and the blocks
`Q y y'` (output `y`, input `y'`) of the passage of the code of the readers through the first
orientation, the cup law (`CupLawRaw`) asks `ρ_x Q_(y y') (ρ'_y)ᵀ = 0` for `x ≠ y'`. On the genuine cup
`∑_u e_u ⊗ e_u` the operator `A ⊗ B` acts as `A Bᵀ`; the opened readers at the two legs of a cup, the
second passed through the first leg, are `∑ R(γ_i x) R(γ_j y') ⊗ ρ_x Q_(y y') ⊗ ρ'_y`, so the cup law is the
diagonal law of the cup (`EvenDatumCore.cupDiag`).

* `cupLawRaw_of_under`: the law from a matched block, `Q_(y, τ y) (ρ'_y)ᵀ = (ρ'_y)ᵀ` and
  `ρ_x (ρ'_y)ᵀ = 0` for `x ≠ τ y`.
* `sortFlip_eq`: the two orientations of a name are read by the same code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.CopyPartition

open Matrix

variable {Y : Type} [Fintype Y]

/-- **The cup law of two readers of the orientations of a name** (Lemmas 13.23 and 14.34): with `Q y y'` the
block of the passage of the code through the first orientation at output `y` and input `y'`, the
reader `ρ` of the first orientation at `x`, the block `Q y y'` and the transposed reader `ρ'` of the
second orientation at `y` multiply to zero unless `x = y'`. -/
def CupLawRaw {X : Type} (ρ : X → Matrix Y Y ℂ) (Q : X → X → Matrix Y Y ℂ) (ρ' : X → Matrix Y Y ℂ) : Prop :=
  ∀ x y y', x ≠ y' → ρ x * Q y y' * (ρ' y)ᵀ = 0

/-- The cup law from a matched block (Lemma 14.32): if the transposed second reader at `y` lies under
the block `Q y (τ y)` and meets the first reader only at `τ y`, the cup law holds. -/
theorem cupLawRaw_of_under {X : Type} [DecidableEq X] {ρ : X → Matrix Y Y ℂ} {Q : X → X → Matrix Y Y ℂ}
    {ρ' : X → Matrix Y Y ℂ}
    (row : ∀ y a b, Q y a * Q y b = if a = b then Q y a else 0) (τ : X → X)
    (under : ∀ y, Q y (τ y) * (ρ' y)ᵀ = (ρ' y)ᵀ) (meet : ∀ x y, x ≠ τ y → ρ x * (ρ' y)ᵀ = 0) :
    CupLawRaw ρ Q ρ' := by
  intro x y y' hx
  have split : ρ x * Q y y' * (ρ' y)ᵀ = ρ x * (Q y y' * Q y (τ y)) * (ρ' y)ᵀ := by
    conv_lhs => rw [← under y]
    simp only [Matrix.mul_assoc]
  rw [split, row]
  by_cases e : y' = τ y
  · subst e
    simp only [↓reduceIte]
    rw [Matrix.mul_assoc, under y]
    exact meet x y hx
  · simp only [e, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

/-- The two orientations of a name read by codes of the same sort. -/
theorem sortFlip_eq {σ : Type} (sort : Bool → σ) (h : sort true = sort false) : ∀ o, sort o = sort (!o)
  | true => h
  | false => h.symm

end SymPlGH.CopyPartition
