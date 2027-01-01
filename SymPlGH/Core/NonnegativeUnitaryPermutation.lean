module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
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
# Nonnegative unitaries are permutation matrices
-/

@[expose] public section

namespace SymPlGH

open scoped Classical ComplexOrder Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Column and row orthogonality force one nonzero entry in
each column. Its value is one by normalization. -/
theorem exists_permutation_of_nonnegative_unitary (U : Matrix I I ℂ)
    (iso : Uᴴ * U = 1) (coiso : U * Uᴴ = 1) (nonnegative : ∀ a b, 0 ≤ U a b) :
    ∃ p : I ≃ I, ∀ a b, U a b = if a = p b then 1 else 0 := by
  have real (a b : I) : star (U a b) = U a b :=
    (IsSelfAdjoint.of_nonneg (nonnegative a b)).star_eq
  have norms (b : I) : ∑ a, U a b * U a b = 1 := by
    have h := congrArg (fun M : Matrix I I ℂ => M b b) iso
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, real, Matrix.one_apply_eq] using h
  have someEntry (b : I) : ∃ a, U a b ≠ 0 := by
    by_contra! zero
    have h : (0 : ℂ) = 1 := by
      simpa only [zero, zero_mul, Finset.sum_const_zero] using norms b
    exact zero_ne_one h
  choose p live using someEntry
  have sole (a b : I) (nz : U a b ≠ 0) : a = p b := by
    by_contra unequal
    have h := congrArg (fun M : Matrix I I ℂ => M a (p b)) coiso
    have sum : ∑ c, U a c * U (p b) c = 0 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, real, Matrix.one_apply_ne unequal] using h
    have term := (Finset.sum_eq_zero_iff_of_nonneg
      (fun c _ => mul_nonneg (nonnegative a c) (nonnegative (p b) c))).mp sum b (Finset.mem_univ b)
    exact (mul_ne_zero nz (live b)) term
  have injective : Function.Injective p := by
    intro b c same
    by_contra unequal
    have h := congrArg (fun M : Matrix I I ℂ => M b c) iso
    have sum : ∑ a, U a b * U a c = 0 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, real, Matrix.one_apply_ne unequal] using h
    have term := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (nonnegative a b) (nonnegative a c))).mp sum (p b) (Finset.mem_univ (p b))
    exact (mul_ne_zero (live b) (same ▸ live c)) term
  let e := Equiv.ofBijective p ⟨injective, Finite.injective_iff_surjective.mp injective⟩
  refine ⟨e, fun a b => ?_⟩
  change U a b = if a = p b then 1 else 0
  by_cases h : a = p b
  · subst a
    rw [ite_eq_left rfl]
    have norm : U (p b) b * U (p b) b = 1 := by
      rw [← norms b]
      symm
      apply Finset.sum_eq_single (p b)
      · intro a _ ne
        simp only [not_ne_iff.mp (fun nz => ne (sole a b nz)), zero_mul]
      · simp
    exact (mul_self_inj_of_nonneg (nonnegative (p b) b) zero_le_one).mp
      (norm.trans (mul_one 1).symm)
  · exact (not_ne_iff.mp (fun nz => h (sole a b nz))).trans (ite_eq_right h).symm

end SymPlGH
