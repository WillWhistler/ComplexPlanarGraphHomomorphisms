module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
# An action of coordinates conjugated by a unitary (Section 15)

For an action `A` of the coordinates of an opened word on a letter and a unitary `U` of the letter, the conjugate action
`w ↦ Uᴴ A_w U` (`conjAct`) keeps the range law (`conjAct_range`), the product law (`conjAct_mul`), the unit law
(`conjAct_unit`) and the adjoint law (`conjAct_star`) with the same matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- **An action conjugated by a matrix**: `w ↦ Uᴴ A_w U`. -/
def conjAct (U : Matrix Y Y ℂ) (A : X → Matrix Y Y ℂ) (w : X) : Matrix Y Y ℂ := Uᴴ * A w * U

/-- A linear combination of a conjugated action is the conjugated linear combination. -/
theorem sum_smul_conjAct (U : Matrix Y Y ℂ) (A : X → Matrix Y Y ℂ) (c : X → ℂ) :
    ∑ w, c w • conjAct U A w = Uᴴ * (∑ w, c w • A w) * U := by
  simp only [conjAct, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- The conjugate action keeps the range law. -/
theorem conjAct_range (U : Matrix Y Y ℂ) {A : X → Matrix Y Y ℂ} {M : Matrix X X ℂ}
    (h : ∀ v, ∑ w, M w v • A w = A v) (v : X) : ∑ w, M w v • conjAct U A w = conjAct U A v := by
  rw [sum_smul_conjAct, h v]; rfl

/-- The conjugate action by a unitary keeps the product law. -/
theorem conjAct_mul {U : Matrix Y Y ℂ} (hU : U * Uᴴ = 1) {A : X → Matrix Y Y ℂ} {μ : Matrix X (X × X) ℂ}
    (h : ∀ w w', A w * A w' = ∑ v, μ v (w, w') • A v) (w w' : X) :
    conjAct U A w * conjAct U A w' = ∑ v, μ v (w, w') • conjAct U A v := by
  rw [sum_smul_conjAct, ← h w w']
  simp only [conjAct, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]

/-- The conjugate action by a unitary keeps the unit law. -/
theorem conjAct_unit {U : Matrix Y Y ℂ} (hU : Uᴴ * U = 1) {A : X → Matrix Y Y ℂ} {u : X → ℂ}
    (h : ∑ w, u w • A w = 1) : ∑ w, u w • conjAct U A w = 1 := by
  rw [sum_smul_conjAct, h, Matrix.mul_one, hU]

/-- The conjugate action keeps the adjoint law. -/
theorem conjAct_star (U : Matrix Y Y ℂ) {A : X → Matrix Y Y ℂ} {S : Matrix X X ℂ}
    (h : ∀ w, (A w)ᴴ = ∑ v, S v w • A v) (w : X) : (conjAct U A w)ᴴ = ∑ v, S v w • conjAct U A v := by
  rw [sum_smul_conjAct, ← h w]
  simp only [conjAct, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Codes
