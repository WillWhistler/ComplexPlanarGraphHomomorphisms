module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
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
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.WithTopology

/-!
# Compact groups of unitary matrix intertwiners

The neutral fibre has finite-dimensional components. Its tensor automorphism
group can be obtained by imposing closed intertwining conditions on a product
of their compact unitary groups.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction

open Matrix
open scoped Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Each entry of a complex unitary matrix has modulus at most one. -/
theorem norm_unitary_entry_le_one (U : Matrix.unitaryGroup n ℂ) (i j : n) :
    ‖U.1 i j‖ ≤ 1 := by
  have h : star U.1 * U.1 = 1 := U.property.1
  have hsum : ∑ k, ‖U.1 k j‖ ^ 2 = (1 : ℝ) := by
    have entry := congrArg (fun A : Matrix n n ℂ => (A j j).re) h
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum,
      Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using entry
  have hentry : ‖U.1 i j‖ ^ 2 ≤ (1 : ℝ) := hsum ▸
    Finset.single_le_sum (fun k _ => sq_nonneg ‖U.1 k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U.1 i j)]

/-- The finite-dimensional complex unitary group is compact for the entry topology. -/
theorem isCompact_unitaryGroup : IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hc : IsCompact {U : Matrix n n ℂ | ∀ i j, U i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall 0 1
  refine hc.of_isClosed_subset (isClosed_unitary (R := Matrix n n ℂ)) ?_
  intro U hU
  exact fun i j => by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      norm_unitary_entry_le_one ⟨U, hU⟩ i j

instance : CompactSpace (Matrix.unitaryGroup n ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryGroup

/-- The tensor-product homomorphism in the ordered pair basis. -/
def unitaryKronecker : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ →*
    Matrix.unitaryGroup (m × n) ℂ where
  toFun U := ⟨U.1.1 ⊗ₖ U.2.1, Matrix.kronecker_mem_unitary U.1.property U.2.property⟩
  map_one' := Subtype.ext Matrix.one_kronecker_one
  map_mul' U V := Subtype.ext (Matrix.mul_kronecker_mul U.1.1 V.1.1 U.2.1 V.2.1)

/-- The Kronecker product of a pair of unitaries has underlying matrix the Kronecker product of
    their matrices. -/
@[simp] theorem unitaryKronecker_val (U : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ) :
    (unitaryKronecker U).1 = U.1.1 ⊗ₖ U.2.1 := rfl

/-- The Kronecker product of unitaries is continuous. -/
@[fun_prop]
theorem continuous_unitaryKronecker :
    Continuous (unitaryKronecker (m := m) (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have h₁ : Continuous (fun U : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ => U.1.1) :=
    continuous_subtypeVal.comp continuous_fst
  have h₂ : Continuous (fun U : Matrix.unitaryGroup m ℂ × Matrix.unitaryGroup n ℂ => U.2.1) :=
    continuous_subtypeVal.comp continuous_snd
  exact (h₁.matrix_elem i.1 j.1).mul (h₂.matrix_elem i.2 j.2)

variable {G : Type*} [Group G]

/-- The subgroup of elements for which a fixed rectangular matrix intertwines two
unitary representations. -/
def intertwinerSubgroup (P : G →* Matrix.unitaryGroup m ℂ) (Q : G →* Matrix.unitaryGroup n ℂ)
    (A : Matrix n m ℂ) : Subgroup G where
  carrier := {g | (Q g).1 * A = A * (P g).1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (Q g).1 * A = A * (P g).1 at hg
    change (Q h).1 * A = A * (P h).1 at hh
    change (Q (g * h)).1 * A = A * (P (g * h)).1
    simp only [map_mul, Matrix.UnitaryGroup.mul_val]
    rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  inv_mem' {g} hg := by
    change (Q g).1 * A = A * (P g).1 at hg
    change (Q g⁻¹).1 * A = A * (P g⁻¹).1
    have hp : (P g).1 * (P g⁻¹).1 = 1 := by
      change (P g * P g⁻¹).1 = 1
      rw [← map_mul, mul_inv_cancel, map_one, Matrix.UnitaryGroup.one_val]
    have hq : (Q g⁻¹).1 * (Q g).1 = 1 := by
      change (Q g⁻¹ * Q g).1 = 1
      rw [← map_mul, inv_mul_cancel, map_one, Matrix.UnitaryGroup.one_val]
    calc
      (Q g⁻¹).1 * A = ((Q g⁻¹).1 * A) * ((P g).1 * (P g⁻¹).1) := by
        rw [hp, Matrix.mul_one]
      _ = ((Q g⁻¹).1 * ((Q g).1 * A)) * (P g⁻¹).1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ← hg, ← Matrix.mul_assoc]
      _ = A * (P g⁻¹).1 := by rw [← Matrix.mul_assoc, hq, Matrix.one_mul]

/-- A group element lies in the intertwiner subgroup exactly when it intertwines through `A`. -/
@[simp] theorem mem_intertwinerSubgroup (P : G →* Matrix.unitaryGroup m ℂ)
    (Q : G →* Matrix.unitaryGroup n ℂ) (A : Matrix n m ℂ) (g : G) :
    g ∈ intertwinerSubgroup P Q A ↔ (Q g).1 * A = A * (P g).1 := Iff.rfl

/-- The subgroup of intertwined pairs is closed. -/
theorem isClosed_intertwinerSubgroup [TopologicalSpace G]
    (P : G →* Matrix.unitaryGroup m ℂ) (Q : G →* Matrix.unitaryGroup n ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (A : Matrix n m ℂ) :
    IsClosed (intertwinerSubgroup P Q A : Set G) :=
  isClosed_eq ((continuous_subtypeVal.comp hQ).matrix_mul continuous_const)
    (continuous_const.matrix_mul (continuous_subtypeVal.comp hP))

end SymPlGH.NeutralReconstruction
