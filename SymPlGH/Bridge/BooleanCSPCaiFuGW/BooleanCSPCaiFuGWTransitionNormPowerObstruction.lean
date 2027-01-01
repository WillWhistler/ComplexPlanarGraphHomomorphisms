module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Module.Torsion.Free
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
public import Mathlib.Algebra.EuclideanDomain.Int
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
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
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
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Unequal eigenvalue norms obstruct projectively torsion transitions

This is the pure matrix-power step used when Kowalczyk's specified-degree
recursive gadgets select a binary transition. The equations use the
repository's matrix action `Matrix.mulVec`; no diagonalizability,
invertibility, physical gadget, or query premise is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A matrix power acts on an ordinary right eigenvector by the
corresponding eigenvalue power. -/
theorem complexTransition_pow_mulVec_eigen
    (M : Matrix I I ℂ) (v : I → ℂ) (value : ℂ)
    (heigen : M *ᵥ v = value • v) (n : ℕ) :
    M ^ n *ᵥ v = value ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heigen,
        Matrix.mulVec_smul, ih, pow_succ, smul_smul]
      rw [mul_comm (value ^ n) value]

/-- Two nonzero complex eigenvectors with eigenvalues of unequal norms
rule out every positive scalar matrix power. -/
theorem complexTransition_noScalarPositivePower
    (M : Matrix I I ℂ)
    (v w : I → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (value other : ℂ)
    (heigenV : M *ᵥ v = value • v)
    (heigenW : M *ᵥ w = other • w)
    (hnorm : ‖value‖ ≠ ‖other‖)
    (n : ℕ) (hn : 0 < n) (scalar : ℂ) :
    M ^ n ≠ scalar • (1 : Matrix I I ℂ) := by
  intro hpower
  have hvalue : value ^ n = scalar := by
    apply smul_left_injective ℂ hv
    calc
      value ^ n • v = M ^ n *ᵥ v :=
        (complexTransition_pow_mulVec_eigen M v value heigenV n).symm
      _ = scalar • v := by rw [hpower, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hother : other ^ n = scalar := by
    apply smul_left_injective ℂ hw
    calc
      other ^ n • w = M ^ n *ᵥ w :=
        (complexTransition_pow_mulVec_eigen M w other heigenW n).symm
      _ = scalar • w := by rw [hpower, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hnormPow : ‖value‖ ^ n = ‖other‖ ^ n := by
    simpa only [norm_pow] using congrArg norm (hvalue.trans hother.symm)
  exact hnorm ((pow_left_inj₀ (norm_nonneg value) (norm_nonneg other)
    (Nat.ne_of_gt hn)).mp hnormPow)

/-- An injective exact-field presentation into the complex numbers
inherits the same obstruction, for scalars in the original field.
The transition is an arbitrary finite square matrix; in particular this
applies to the `Fin 2` transitions of the degree-specified gadgets. -/
theorem transition_noScalarPositivePower_of_complexEmbedding
    {K : Type*} [Field K] (embed : K →+* ℂ)
    (M : Matrix I I K)
    (v w : I → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (value other : ℂ)
    (heigenV : M.map embed *ᵥ v = value • v)
    (heigenW : M.map embed *ᵥ w = other • w)
    (hnorm : ‖value‖ ≠ ‖other‖)
    (n : ℕ) (hn : 0 < n) (scalar : K) :
    M ^ n ≠ scalar • (1 : Matrix I I K) := by
  intro hpower
  have hpowerComplex : (M.map embed) ^ n =
      (embed scalar) • (1 : Matrix I I ℂ) := by
    rw [← Matrix.map_pow, hpower]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.map_apply, Matrix.smul_apply]
    · simp [Matrix.map_apply, Matrix.smul_apply, hij]
  exact complexTransition_noScalarPositivePower
    (M.map embed) v w hv hw value other heigenV heigenW
    hnorm n hn (embed scalar) hpowerComplex

end SymPlGH.Bridge
