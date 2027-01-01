module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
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
public import Mathlib.Algebra.CharZero.Quotient
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Analytic.Within
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.Rolle
public import Mathlib.Topology.WithTopology

/-!
# Sample points for a sign condition on the line (Lemma 17.29)

Section 45: all sign patterns on the line occur at a root of `P`, at a root of
`P'` between two consecutive distinct roots of `P` by Rolle's theorem, or on a
tail where leading terms suffice, where `P` is the product of the nonconstant
tested polynomials.

* `eventually_sign_eq_atTop`, `eventually_sign_eq_atBot`: tails, read from the
  leading coefficient and the degree, stated with them as explicit data.
* `sample_points`: every sign list realized on `ℝ` by a family of nonzero
  polynomials is realized at a root of the product `P`, at a root of `P'`, or is
  one of the two tail lists.
* `exists_topSigns`, `exists_botSigns`: both tail lists are realized.

Reference: Section 45, sentences about real numbers.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Filter Set

/-- The sign list of a family of real polynomials at `x`. -/
noncomputable def signList (F : List ℝ[X]) (x : ℝ) : List SignType :=
  F.map fun p => SignType.sign (p.eval x)

/-- Signs at `+∞`: the signs of the leading coefficients. -/
noncomputable def topSigns (F : List ℝ[X]) : List SignType :=
  F.map fun p => SignType.sign p.leadingCoeff

/-- Signs at `-∞`: `sign (lc p) * (-1)^(deg p)`. -/
noncomputable def botSigns (F : List ℝ[X]) : List SignType :=
  F.map fun p => SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff)

/-- The tail at `+∞` of a nonzero real polynomial with degree `d` and leading
coefficient `c` has the sign of `c`.  See Lemma 17.29. -/
theorem eventually_sign_eq_atTop (p : ℝ[X]) (d : ℕ) (c : ℝ) (hd : p.natDegree = d)
    (hc : p.coeff d = c) (hc0 : c ≠ 0) :
    ∀ᶠ x in atTop, SignType.sign (p.eval x) = SignType.sign c := by
  have hlc : p.leadingCoeff = c := by rw [leadingCoeff, hd, hc]
  by_cases hd0 : d = 0
  · subst hd0
    have hpc : p = C c := by rw [eq_C_of_natDegree_eq_zero hd, hc]
    exact Eventually.of_forall fun x => by rw [hpc, eval_C]
  have hdeg : 0 < p.degree := by
    rw [degree_eq_natDegree (fun h => by simp [h] at hlc; exact hc0 hlc.symm), hd]
    exact_mod_cast Nat.pos_of_ne_zero hd0
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · have hdeg' : 0 < (-p).degree := by rwa [degree_neg]
    have ht := tendsto_atTop_of_leadingCoeff_nonneg (P := -p) hdeg'
      (by rw [leadingCoeff_neg, hlc]; linarith)
    filter_upwards [ht.eventually_gt_atTop 0] with x hx
    rw [eval_neg] at hx
    rw [sign_neg (by linarith), sign_neg hneg]
  · have ht := tendsto_atTop_of_leadingCoeff_nonneg (P := p) hdeg (by rw [hlc]; exact hpos.le)
    filter_upwards [ht.eventually_gt_atTop 0] with x hx
    rw [sign_pos hx, sign_pos hpos]

/-- The tail at `-∞` of a nonzero real polynomial with degree `d` and leading
coefficient `c` has the sign of `(-1)^d c`.  See Lemma 17.29. -/
theorem eventually_sign_eq_atBot (p : ℝ[X]) (d : ℕ) (c : ℝ) (hd : p.natDegree = d)
    (hc : p.coeff d = c) (hc0 : c ≠ 0) :
    ∀ᶠ x in atBot, SignType.sign (p.eval x) = SignType.sign ((-1) ^ d * c) := by
  have hlc : p.leadingCoeff = c := by rw [leadingCoeff, hd, hc]
  set q := p.comp (-X) with hq
  have hqlc : q.leadingCoeff = (-1) ^ d * c := by rw [hq, comp_neg_X_leadingCoeff_eq, hd, hlc]
  have hq0 : (-1 : ℝ) ^ d * c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hc0
  have h := eventually_sign_eq_atTop q q.natDegree _ rfl hqlc hq0
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with x hx
  simpa [hq, eval_comp] using hx

/-- A polynomial with no root on `[y, z]` has the same sign at `y` and `z`. -/
theorem sign_eq_of_no_root (p : ℝ[X]) {y z : ℝ} (hyz : y ≤ z)
    (h : ∀ t ∈ Icc y z, p.eval t ≠ 0) :
    SignType.sign (p.eval y) = SignType.sign (p.eval z) := by
  have hy := h y ⟨le_rfl, hyz⟩
  have hz := h z ⟨hyz, le_rfl⟩
  have hc : ContinuousOn (fun t => p.eval t) (Icc y z) := p.continuous.continuousOn
  rcases lt_or_gt_of_ne hy with hy' | hy' <;> rcases lt_or_gt_of_ne hz with hz' | hz'
  · rw [sign_neg hy', sign_neg hz']
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hyz hc ⟨hy'.le, hz'.le⟩
    exact absurd ht0 (h t ht)
  · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hyz hc ⟨hz'.le, hy'.le⟩
    exact absurd ht0 (h t ht)
  · rw [sign_pos hy', sign_pos hz']

/-- The sign list is constant on an interval free of roots of the product. -/
theorem signList_eq_of_no_root (F : List ℝ[X]) {y z : ℝ} (hyz : y ≤ z)
    (h : ∀ t ∈ Icc y z, F.prod.eval t ≠ 0) : signList F y = signList F z := by
  refine List.map_congr_left fun p hp => sign_eq_of_no_root p hyz fun t ht h0 => h t ht ?_
  obtain ⟨q, hq⟩ := List.dvd_prod hp
  rw [hq, eval_mul, h0, zero_mul]

/-- For large `x` the signs of nonzero polynomials are their signs at infinity. -/
theorem eventually_signList_atTop (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∀ᶠ x in atTop, signList F x = topSigns F := by
  classical
  have : ∀ᶠ x in atTop, ∀ p ∈ F.toFinset,
      SignType.sign (p.eval x) = SignType.sign p.leadingCoeff := by
    rw [eventually_all_finset]
    intro p hp
    exact eventually_sign_eq_atTop p _ _ rfl rfl
      (leadingCoeff_ne_zero.2 (hF p (List.mem_toFinset.1 hp)))
  filter_upwards [this] with x hx
  exact List.map_congr_left fun p hp => hx p (List.mem_toFinset.2 hp)

/-- For very negative `x` the signs of nonzero polynomials are their signs at minus infinity. -/
theorem eventually_signList_atBot (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∀ᶠ x in atBot, signList F x = botSigns F := by
  classical
  have : ∀ᶠ x in atBot, ∀ p ∈ F.toFinset,
      SignType.sign (p.eval x) = SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) := by
    rw [eventually_all_finset]
    intro p hp
    exact eventually_sign_eq_atBot p _ _ rfl rfl
      (leadingCoeff_ne_zero.2 (hF p (List.mem_toFinset.1 hp)))
  filter_upwards [this] with x hx
  exact List.map_congr_left fun p hp => hx p (List.mem_toFinset.2 hp)

/-- The sign list at `+∞` is realized. -/
theorem exists_topSigns (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ x, signList F x = topSigns F :=
  (eventually_signList_atTop F hF).exists

/-- The sign list at `-∞` is realized. -/
theorem exists_botSigns (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) :
    ∃ x, signList F x = botSigns F :=
  (eventually_signList_atBot F hF).exists

/-- **Sample points** (Lemma 17.29).  For a family `F` of nonzero real polynomials
with product `P`, every sign list realized at some `x` is realized at a root of
`P`, at a root of `P'` (between two consecutive roots of `P`, by Rolle), or is the
sign list of a tail. -/
theorem sample_points (F : List ℝ[X]) (hF : ∀ p ∈ F, p ≠ 0) (x : ℝ) :
    (∃ y ∈ F.prod.roots, signList F y = signList F x) ∨
      (∃ y ∈ (derivative F.prod).roots, signList F y = signList F x) ∨
      signList F x = topSigns F ∨ signList F x = botSigns F := by
  classical
  set P := F.prod with hP
  have hP0 : P ≠ 0 := List.prod_ne_zero fun h => hF 0 h rfl
  by_cases hx : P.eval x = 0
  · exact Or.inl ⟨x, (mem_roots hP0).2 hx, rfl⟩
  set S := P.roots.toFinset with hS
  have hmemS : ∀ t, t ∈ S ↔ P.eval t = 0 := fun t => by
    rw [hS, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
  by_cases hB : (S.filter (fun t => x < t)).Nonempty
  · by_cases hA : (S.filter (fun t => t < x)).Nonempty
    · -- between two consecutive roots: Rolle
      set a := (S.filter (fun t => t < x)).max' hA with ha
      set b := (S.filter (fun t => x < t)).min' hB with hb
      have haS := Finset.mem_filter.1 (Finset.max'_mem _ hA)
      have hbS := Finset.mem_filter.1 (Finset.min'_mem _ hB)
      rw [← ha] at haS
      rw [← hb] at hbS
      have hab : a < b := haS.2.trans hbS.2
      have hPa := (hmemS a).1 haS.1
      have hPb := (hmemS b).1 hbS.1
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero (f := fun t => P.eval t) hab
        P.continuous.continuousOn
        (by rw [hPa, hPb])
      rw [Polynomial.deriv] at hdc
      have hd0 : derivative P ≠ 0 := by
        intro h
        rw [eq_C_of_derivative_eq_zero h, eval_C] at hPa
        apply hP0
        rw [eq_C_of_derivative_eq_zero h, hPa, C_0]
      have hfree : ∀ t ∈ Ioo a b, P.eval t ≠ 0 := by
        intro t ht h0
        rcases lt_trichotomy t x with h | h | h
        · have : t ≤ a := Finset.le_max' _ t (Finset.mem_filter.2 ⟨(hmemS t).2 h0, h⟩)
          exact absurd ht.1 (not_lt.2 this)
        · exact hx (h ▸ h0)
        · have : b ≤ t := Finset.min'_le _ t (Finset.mem_filter.2 ⟨(hmemS t).2 h0, h⟩)
          exact absurd ht.2 (not_lt.2 this)
      refine Or.inr (Or.inl ⟨c, (mem_roots hd0).2 hdc, ?_⟩)
      rcases le_total c x with hcx | hcx
      · exact signList_eq_of_no_root F hcx fun t ht =>
          hfree t ⟨hc.1.trans_le ht.1, ht.2.trans_lt hbS.2⟩
      · exact (signList_eq_of_no_root F hcx fun t ht =>
          hfree t ⟨haS.2.trans_le ht.1, ht.2.trans_lt hc.2⟩).symm
    · -- no root below `x`: the tail at `-∞`
      rw [Finset.not_nonempty_iff_eq_empty] at hA
      obtain ⟨y, hy, hyx⟩ := ((eventually_signList_atBot F hF).and
        (eventually_le_atBot x)).exists
      refine Or.inr (Or.inr (Or.inr ?_))
      rw [← hy]
      refine (signList_eq_of_no_root F hyx fun t ht h0 => ?_).symm
      rcases eq_or_lt_of_le ht.2 with h | h
      · exact hx (h ▸ h0)
      · have : t ∈ S.filter (fun t => t < x) := Finset.mem_filter.2 ⟨(hmemS t).2 h0, h⟩
        rw [hA] at this
        exact Finset.notMem_empty _ this
  · -- no root above `x`: the tail at `+∞`
    rw [Finset.not_nonempty_iff_eq_empty] at hB
    obtain ⟨y, hy, hyx⟩ := ((eventually_signList_atTop F hF).and
      (eventually_ge_atTop x)).exists
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [← hy]
    refine signList_eq_of_no_root F hyx fun t ht h0 => ?_
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact hx (h ▸ h0)
    · have : t ∈ S.filter (fun t => x < t) := Finset.mem_filter.2 ⟨(hmemS t).2 h0, h⟩
      rw [hB] at this
      exact Finset.notMem_empty _ this

end SymPlGH.Decision.RealTest
