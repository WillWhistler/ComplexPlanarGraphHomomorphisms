module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Sylvester's law of inertia for sums of weighted squares

The decision method of Section 45 computes the signature of a real
quadratic form by diagonalizing it by congruence.  The signature is well defined
because of Sylvester's law of inertia, which Mathlib does not contain in this
form (it has the existence of a diagonalization,
`QuadraticForm.equivalent_signType_weighted_sum_squared`, but no invariance).

We state the law for a function `q` on a finite-dimensional real space written
in two ways as a weighted sum of squares of linear coordinates
`q u = ∑ i, d i * (ℓ u i) ^ 2`.  When the coordinate maps are injective and
the number of coordinates equals the dimension, the numbers of positive and of
negative weights agree, hence so do the sign sums.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Finset

/-- Sum of the signs of a finite family in an ordered field, as an integer. -/
def signSum {K : Type*} [Field K] [LinearOrder K] {ι : Type*} [Fintype ι] (d : ι → K) : ℤ :=
  ∑ i, ((SignType.sign (d i) : SignType) : ℤ)

/-- The sign sum is the number of positive minus the number of negative entries. -/
theorem signSum_eq_card_sub_card {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι : Type*} [Fintype ι] (f : ι → K) :
    signSum f = (Fintype.card {i // 0 < f i} : ℤ) - Fintype.card {i // 0 < -f i} := by
  classical
  simp only [signSum, Fintype.card_subtype, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (f i) 0 with h | h | h
  · simp [h, h.not_gt, neg_pos.2 h]
  · simp [h]
  · simp [h, (neg_neg_iff_pos.2 h).le.not_gt]

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One half of Sylvester's law: the positive index of one weighted-square
representation with injective coordinates is at most that of any other.
See Lemma 17.29. -/
theorem card_pos_le_of_sum_sq [FiniteDimensional ℝ V] (q : V → ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (ℓ : V →ₗ[ℝ] ι → ℝ) (m : V →ₗ[ℝ] κ → ℝ) (hℓ : Function.Injective ℓ)
    (hcard : Fintype.card ι ≤ Module.finrank ℝ V)
    (hq₁ : ∀ u, q u = ∑ i, d i * ℓ u i ^ 2) (hq₂ : ∀ u, q u = ∑ k, e k * m u k ^ 2) :
    Fintype.card {i // 0 < d i} ≤ Fintype.card {k // 0 < e k} := by
  classical
  let T : V →ₗ[ℝ] ({i // ¬ 0 < d i} → ℝ) × ({k // 0 < e k} → ℝ) :=
    LinearMap.prod (LinearMap.pi fun i => (LinearMap.proj (i : ι)).comp ℓ)
      (LinearMap.pi fun k => (LinearMap.proj (k : κ)).comp m)
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have h1 : ∀ i, ¬ 0 < d i → ℓ u i = 0 := fun i hi => by
      have := congrArg (fun p => p.1 ⟨i, hi⟩) hu
      simpa [T] using this
    have h2 : ∀ k, 0 < e k → m u k = 0 := fun k hk => by
      have := congrArg (fun p => p.2 ⟨k, hk⟩) hu
      simpa [T] using this
    have hle : q u ≤ 0 := by
      rw [hq₂]
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : 0 < e k
      · simp [h2 k hk]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hk) (sq_nonneg _)
    have hterm : ∀ i, 0 ≤ d i * ℓ u i ^ 2 := fun i => by
      by_cases hi : 0 < d i
      · exact mul_nonneg hi.le (sq_nonneg _)
      · simp [h1 i hi]
    have hzero : ∑ i, d i * ℓ u i ^ 2 = 0 :=
      le_antisymm (by rw [← hq₁]; exact hle) (Finset.sum_nonneg fun i _ => hterm i)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 hzero
    apply hℓ
    rw [map_zero]
    funext i
    by_cases hi : 0 < d i
    · have := hall i (mem_univ _)
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hi.ne'
      · simpa using h
    · simpa using h1 i hi
  have hle := LinearMap.finrank_le_finrank_of_injective hT
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at hle
  have hsplit := Fintype.card_subtype_compl (fun i => 0 < d i)
  have h' := Fintype.card_subtype_le (fun i => 0 < d i)
  omega

/-- Sylvester's law of inertia: two weighted-square representations of the same
function with injective coordinate maps, each with exactly as many coordinates as
the dimension, have equal sign sums.  See Lemma 17.29. -/
theorem signSum_eq_of_sum_sq [FiniteDimensional ℝ V] (q : V → ℝ) (d : ι → ℝ) (e : κ → ℝ)
    (ℓ : V →ₗ[ℝ] ι → ℝ) (m : V →ₗ[ℝ] κ → ℝ) (hℓ : Function.Injective ℓ)
    (hm : Function.Injective m) (hι : Fintype.card ι = Module.finrank ℝ V)
    (hκ : Fintype.card κ = Module.finrank ℝ V)
    (hq₁ : ∀ u, q u = ∑ i, d i * ℓ u i ^ 2) (hq₂ : ∀ u, q u = ∑ k, e k * m u k ^ 2) :
    signSum d = signSum e := by
  classical
  have p1 := card_pos_le_of_sum_sq q d e ℓ m hℓ hι.le hq₁ hq₂
  have p2 := card_pos_le_of_sum_sq q e d m ℓ hm hκ.le hq₂ hq₁
  have n1 := card_pos_le_of_sum_sq (fun u => -q u) (fun i => -d i) (fun k => -e k) ℓ m hℓ hι.le
    (fun u => by simp [hq₁, Finset.sum_neg_distrib])
    (fun u => by simp [hq₂, Finset.sum_neg_distrib])
  have n2 := card_pos_le_of_sum_sq (fun u => -q u) (fun k => -e k) (fun i => -d i) m ℓ hm hκ.le
    (fun u => by simp [hq₂, Finset.sum_neg_distrib])
    (fun u => by simp [hq₁, Finset.sum_neg_distrib])
  rw [signSum_eq_card_sub_card d, signSum_eq_card_sub_card e]
  have : Fintype.card {i // 0 < d i} = Fintype.card {k // 0 < e k} := le_antisymm p1 p2
  have : Fintype.card {i // 0 < -d i} = Fintype.card {k // 0 < -e k} := le_antisymm n1 n2
  omega

end

end SymPlGH.Decision.RealTest
