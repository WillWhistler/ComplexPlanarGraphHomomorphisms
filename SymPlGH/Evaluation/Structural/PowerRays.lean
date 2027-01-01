module

public import SymPlGH.Core.ProjectiveFrame
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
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
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# Pointwise powers on finitely many rays

See Theorem 17.5: its Hadamard powers are realisable, so its nonzero entries have one modulus, and its pointwise powers
are point-conditioned, so its nonzero values have one
modulus. For a function whose positive pointwise powers lie on finitely many projective
rays, any two positive values are equal.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open scoped ComplexOrder

/-- The positive pointwise powers of a function lie on finitely many rays. -/
def FinitePointwiseRays {α : Type} (g : α → ℂ) : Prop :=
  (Set.range fun k : ℕ => projectiveRay ℂ (g ^ (k + 1))).Finite

/-- Two nonzero values of a function with finitely many pointwise power rays have a common
power. -/
theorem exists_pow_eq_of_finitePointwiseRays {α : Type} {g : α → ℂ} (rays : FinitePointwiseRays g)
    {a b : α} (ha : g a ≠ 0) (hb : g b ≠ 0) : ∃ m : ℕ, 0 < m ∧ g a ^ m = g b ^ m := by
  have : Finite (Set.range fun k : ℕ => projectiveRay ℂ (g ^ (k + 1))) := rays.to_subtype
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨projectiveRay ℂ (g ^ (k + 1)), k, rfl⟩ :
      Set.range fun k : ℕ => projectiveRay ℂ (g ^ (k + 1))))
  have hray : projectiveRay ℂ (g ^ (i + 1)) = projectiveRay ℂ (g ^ (j + 1)) :=
    congrArg Subtype.val hij
  -- symmetric in i, j: reduce to i < j
  have key : ∀ i j : ℕ, i < j → projectiveRay ℂ (g ^ (i + 1)) = projectiveRay ℂ (g ^ (j + 1)) →
      ∃ m : ℕ, 0 < m ∧ g a ^ m = g b ^ m := by
    intro i j hlt hr
    obtain ⟨c, hc⟩ := (projectiveRay_eq_iff ℂ _ _).mp hr
    have entry : ∀ z, g z ≠ 0 → g z ^ (j - i) = (c : ℂ) := by
      intro z hz
      have h := congrFun hc z
      simp only [Units.smul_def, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at h
      have hj : g z ^ (j + 1) = g z ^ (i + 1) * g z ^ (j - i) := by
        rw [← pow_add]; congr 1; omega
      rw [hj] at h
      exact (mul_left_cancel₀ (pow_ne_zero (i + 1) hz) (by rw [← h, mul_comm])).symm
    exact ⟨j - i, by omega, by rw [entry a ha, entry b hb]⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact key i j h hray
  · exact key j i h hray.symm

/-- **Positive values are equal**: two positive values of a function whose pointwise powers lie
on finitely many rays coincide. -/
theorem eq_of_finitePointwiseRays {α : Type} {g : α → ℂ} (rays : FinitePointwiseRays g)
    {a b : α} (ha : 0 < g a) (hb : 0 < g b) : g a = g b := by
  obtain ⟨m, hm, h⟩ := exists_pow_eq_of_finitePointwiseRays rays ha.ne' hb.ne'
  obtain ⟨ra, hra, hae⟩ : ∃ r : ℝ, 0 < r ∧ g a = r :=
    ⟨(g a).re, (Complex.pos_iff.mp ha).1, Complex.ext rfl (by simp [(Complex.pos_iff.mp ha).2])⟩
  obtain ⟨rb, hrb, hbe⟩ : ∃ r : ℝ, 0 < r ∧ g b = r :=
    ⟨(g b).re, (Complex.pos_iff.mp hb).1, Complex.ext rfl (by simp [(Complex.pos_iff.mp hb).2])⟩
  rw [hae, hbe] at h ⊢
  have hr : ra ^ m = rb ^ m := by exact_mod_cast h
  have := (pow_left_inj₀ hra.le hrb.le hm.ne').mp hr
  rw [this]

end SymPlGH.Evaluation.Structural
