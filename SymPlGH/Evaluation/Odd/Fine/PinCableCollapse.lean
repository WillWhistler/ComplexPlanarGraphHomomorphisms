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
# The summed centre cut moves along the pin cable (Lemma 15.17)

Lemma 15.17 (centrality of comparisons: the sum over the points is invariant under the
simultaneous action on the two factors; positions move under grades).

Let the points `c` of a code move through a passage by blocks `B_(c' c)`, and let the slices be combinations of pin
blocks, `S_c = Σ_r χ_c(r) Π_r`. When the pin weights `χ(r)` move among themselves by the blocks `M_(x r)` of a pin
cable, `Σ_c χ_c(r) B_(c' c) = Σ_x χ_(c')(x) M_(x r)`, the moved slices are the combinations of the pin blocks moved
along the cable: `Σ_c B_(c' c) ⊗ S_c = Σ_x χ_(c')(x) Σ_r M_(x r) ⊗ Π_r` (`Fine.kron_moves_pinCable_collapse`). For a
literal cable, `M_(x r) = [x = r] 1`, this is the literal collapse `Σ_c B_(c' c) ⊗ S_c = 1 ⊗ S_(c')`
(`Fine.kron_moves_pinCable_collapse_literal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {C T m n : Type} [Fintype C] [Fintype T] [DecidableEq T] [Fintype m] [DecidableEq m] [Fintype n]

private theorem kron_sum_left {ι : Type} (s : Finset ι) (f : ι → Matrix m m ℂ) (N : Matrix n n ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ N = ∑ i ∈ s, f i ⊗ₖ N := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kron_sum_right {ι : Type} (s : Finset ι) (M : Matrix m m ℂ) (f : ι → Matrix n n ℂ) :
    M ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, M ⊗ₖ f i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- **The summed centre cut moves along the pin cable** (Lemma 15.17): from `S_c = Σ_r χ_c(r) Π_r` and
`Σ_c χ_c(r) B_(c' c) = Σ_x χ_(c')(x) M_(x r)`, `Σ_c B_(c' c) ⊗ S_c = Σ_x χ_(c')(x) Σ_r M_(x r) ⊗ Π_r`. -/
theorem kron_moves_pinCable_collapse (B : C → C → Matrix m m ℂ) (χ : C → T → ℂ) (Pi : T → Matrix n n ℂ)
    (M : T → T → Matrix m m ℂ) (S : C → Matrix n n ℂ) (hS : ∀ c, S c = ∑ r, χ c r • Pi r)
    (hχ : ∀ c' r, ∑ c, χ c r • B c' c = ∑ x, χ c' x • M x r) (c' : C) :
    ∑ c, B c' c ⊗ₖ S c = ∑ x, χ c' x • ∑ r, M x r ⊗ₖ Pi r := by
  calc ∑ c, B c' c ⊗ₖ S c = ∑ r, (∑ c, χ c r • B c' c) ⊗ₖ Pi r := by
        simp only [hS, kron_sum_right, kron_sum_left, Matrix.kronecker_smul, Matrix.smul_kronecker]
        exact Finset.sum_comm
    _ = ∑ r, (∑ x, χ c' x • M x r) ⊗ₖ Pi r := by simp only [hχ]
    _ = ∑ x, χ c' x • ∑ r, M x r ⊗ₖ Pi r := by
        simp only [kron_sum_left, Matrix.smul_kronecker, Finset.smul_sum]
        exact Finset.sum_comm

end SymPlGH.Evaluation.Odd.Fine
