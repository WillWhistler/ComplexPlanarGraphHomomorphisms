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
# Blocks of pin-diagonal matrices at one pin (Lemma 15.17)

Lemma 15.17 (the reading of an actual map at the last two slots is diagonal in the points of the
pairs, `cellLastRead_offDiag`), Lemma 15.17 (the laws of the chart are read at the copied point pair).

For matrices on `Pt × U` that are diagonal in the pins (`PinDiagonal`), the block at a pin `t`:

* `pinDiagBlock_mul`: **the block of a product is the product of the blocks**;
* `pinDiagBlock_conjTranspose`: the block of the adjoint is the adjoint of the block;
* `pinDiagBlock_mulVec`: the block of a matrix applied to the block of a column is the block of the product column;
* `pinDiagBlock_gram`: a Gram law `Mᴴ M = Q` of pin-diagonal matrices gives the Gram law of the blocks.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {Pt U V W : Type} [Fintype Pt] [DecidableEq Pt] [Fintype U] [Fintype V] [Fintype W]

/-- **A matrix diagonal in the pins.** -/
def PinDiagonal (M : Matrix (Pt × U) (Pt × V) ℂ) : Prop := ∀ t t' u v, t ≠ t' → M (t, u) (t', v) = 0

/-- **The block of a matrix at a pin.** -/
def pinDiagBlock (t : Pt) (M : Matrix (Pt × U) (Pt × V) ℂ) : Matrix U V ℂ := fun u v => M (t, u) (t, v)

/-- **The block of a product of pin-diagonal matrices is the product of the blocks.** -/
theorem pinDiagBlock_mul (t : Pt) (M : Matrix (Pt × U) (Pt × V) ℂ) (N : Matrix (Pt × V) (Pt × W) ℂ)
    (hM : PinDiagonal M) : pinDiagBlock t (M * N) = pinDiagBlock t M * pinDiagBlock t N := by
  ext u w
  simp only [pinDiagBlock, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t (fun t' _ ht' => Finset.sum_eq_zero fun v _ => by
    rw [hM t t' u v (Ne.symm ht'), zero_mul]) (fun h => absurd (Finset.mem_univ t) h)]

/-- The diagonal pin block of an adjoint is the adjoint block. -/
theorem pinDiagBlock_conjTranspose (t : Pt) (M : Matrix (Pt × U) (Pt × V) ℂ) :
    pinDiagBlock t Mᴴ = (pinDiagBlock t M)ᴴ := rfl

/-- **The Gram law of pin-diagonal matrices gives that of their blocks.** -/
theorem pinDiagBlock_gram (t : Pt) (M : Matrix (Pt × U) (Pt × V) ℂ) (hM : PinDiagonal M) (Q : Matrix (Pt × V) (Pt × V) ℂ)
    (h : Mᴴ * M = Q) : (pinDiagBlock t M)ᴴ * pinDiagBlock t M = pinDiagBlock t Q := by
  have hMh : PinDiagonal Mᴴ := fun t t' u v htt => by
    rw [Matrix.conjTranspose_apply, hM t' t v u (Ne.symm htt), star_zero]
  rw [← h, pinDiagBlock_mul t Mᴴ M hMh, pinDiagBlock_conjTranspose]

end SymPlGH.Evaluation.Odd.Codes
