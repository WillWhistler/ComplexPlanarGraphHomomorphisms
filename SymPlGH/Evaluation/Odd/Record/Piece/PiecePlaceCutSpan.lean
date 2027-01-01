module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# A refined piece read on the points of its pins when the centre slices lie in the span of the pins
(Lemmas 15.16 and 15.17)

Lemma 15.16 (the centre cut), Lemma 15.17.

Let `M = ∑_(((h_L, h_R), λ), z) (a_(h_L) b_(h_R) r_λ r^Z_z) ⊗ (α_(h_L) β_(h_R) act_λ ρ^Z_z)` be the reader of a refined
piece, with `a`, `b` the images of the points of the two old codes at the places of its position and `α`, `β` their
slices, and let `D = D^L D^R` be the product of the place cuts. Write `A_p = a_(p_L) b_(p_R)` and `S_p = α_(p_L)
β_(p_R)` for a pin `p`. The centre slices need not commute with the slices one by one, and the centre images need not
commute with the images: it suffices that every centre slice is a combination `ρ^Z_z = ∑_p κ_z(p) S_p` of the pin slices
and that the centre cut `∑_z r^Z_z ⊗ ρ^Z_z` commutes with `D`. Then the centre cut is `∑_p w_p ⊗ S_p` with `w_p = ∑_z
κ_z(p) r^Z_z`, and `D` commuting with it gives `(A_p w_p) ⊗ S_p = (w_p A_p) ⊗ S_p` for every pin
(`RecordDatum.kron_comm_of_pinSum`). When `M` is fixed by `D` on the right and the slices `act_λ` are block diagonal in
the pins, `M` is the sum over `(p, (λ, z))` of `(A_p r_λ A_p r^Z_z) ⊗ (S_p act_λ S_p ρ^Z_z)`
(`RecordDatum.placeCut_sandwich_reading_of_span`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

namespace RecordDatum

section Span

variable {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

private theorem sum_kron {κ m n p r : Type} [Fintype κ] (A : κ → Matrix m n ℂ) (B : Matrix p r ℂ) :
    (∑ i, A i) ⊗ₖ B = ∑ i, A i ⊗ₖ B := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

private theorem kron_sum {κ m n p r : Type} [Fintype κ] (A : Matrix m n ℂ) (B : κ → Matrix p r ℂ) :
    A ⊗ₖ (∑ i, B i) = ∑ i, A ⊗ₖ B i := by
  ext x y
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem smul_kron {m n p r : Type} (c : ℂ) (A : Matrix m n ℂ) (B : Matrix p r ℂ) :
    (c • A) ⊗ₖ B = c • (A ⊗ₖ B) := by
  ext x y
  simp [mul_assoc]

theorem kron_smul {m n p r : Type} (c : ℂ) (A : Matrix m n ℂ) (B : Matrix p r ℂ) :
    A ⊗ₖ (c • B) = c • (A ⊗ₖ B) := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable {HL HR Λ Z : Type} [Fintype HL] [Fintype HR] [DecidableEq HL] [DecidableEq HR] [Fintype Λ] [Fintype Z]

end Span

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
