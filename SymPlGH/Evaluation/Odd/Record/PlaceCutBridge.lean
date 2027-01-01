module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# The cut of a point on the opened strand read on the record pair word (Lemma 15.17)

Lemma 15.17 (both ends of a letter carry positions of `Z`; the opened reader
of a slot on the opened strand `Fin k × Y`; the coordinates of the fused letter and of its
wire word are one type, and the fused letter of the right shore is identified with its wire word through the
source).

The reading of the opened strand `K × (Y₁ × Y₂)` on the record pair word `r × W`, `W ≃ W₁ × W₂`, is
`V = (F ⊗ (A ⊗ B))` reindexed: the frame factor `F`, the identification `A` of the first letter of the pair with the
first record letter (the matching of coordinates on the left shore, the conjugate source on the right shore) and `B`
on the second. For an isometry `A` the cut `1 ⊗ (C ⊗ 1)` of a point on the first letter of the pair is carried to the
position projection `Π = A C Aᴴ` of the first record letter: `(1 ⊗ (Π ⊗ 1)) V = V (1 ⊗ (C ⊗ 1))`
(`placeCut_bridge`), the premise `hPi` of the position of a part read through `V`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r K W W₁ W₂ Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype K] [DecidableEq K] [Fintype W]
  [DecidableEq W] [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- The reading of the opened strand on the record pair word: `F ⊗ (A ⊗ B)` on the coordinates `W ≃ W₁ × W₂`. -/
def strandReading (e : W ≃ W₁ × W₂) (F : Matrix r K ℂ) (A : Matrix W₁ Y₁ ℂ) (B : Matrix W₂ Y₂ ℂ) :
    Matrix (r × W) (K × (Y₁ × Y₂)) ℂ :=
  (F ⊗ₖ (A ⊗ₖ B)).submatrix (Equiv.prodCongr (Equiv.refl r) e) id

end SymPlGH.Evaluation.Odd.Record
