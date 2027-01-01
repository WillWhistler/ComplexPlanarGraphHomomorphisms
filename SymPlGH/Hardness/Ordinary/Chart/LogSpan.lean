module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Analysis.Asymptotics.Prod
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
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
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.WithTopology

/-!
# The logarithms of the stacking parameters span

See Theorem 34.5: with
`t_r(a) = (1 − r^a)/(1 + r^a)`, since `log t_r(a) = −2 r^a + O(r^{2a})`, the
vectors `(log t_{r_1}(a), …, log t_{r_g}(a))`, `a ≥ 1`, span `ℝ^g`: a linear
relation with coefficients `c_u`, divided by `r_u^a` for the largest `r_u`
with `c_u ≠ 0`, tends to `−2 c_u`. So `a_1, …, a_g` with spanning vectors exist.

* `abs_log_stackRatio_add_le`: `|log((1 − x)/(1 + x)) + 2x| ≤ 2x²` for
  `0 < x ≤ 1/2`;
* `eq_zero_of_logRelation`: a linear relation among the functions
  `a ↦ log t_{r_j}(a)` on `a ≥ 1`, for distinct `r_j ∈ (0, 1)`, is trivial;
* `exists_logDet_ne_zero`: exponents `a_u ≥ 1` with
  `det (log t_{r_j}(a_u))_{u,j} ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open Filter Topology
open scoped BigOperators

/-- The stacking parameter `t_r(a) = (1 − r^a)/(1 + r^a)`. -/
def stackRatio (r : ℝ) (a : ℕ) : ℝ := (1 - r ^ a) / (1 + r ^ a)

/-- For `0 < x ≤ 1/2`, `|log ((1 - x) / (1 + x)) + 2 x| ≤ 2 x ^ 2`. -/
theorem abs_log_stackRatio_add_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    |Real.log ((1 - x) / (1 + x)) + 2 * x| ≤ 2 * x ^ 2 := by
  have hm : 0 < 1 - x := by linarith
  have hp : 0 < 1 + x := by linarith
  rw [Real.log_div hm.ne' hp.ne']
  have a1 := Real.log_le_sub_one_of_pos hm
  have a2 := Real.one_sub_inv_le_log_of_pos hm
  have b1 := Real.log_le_sub_one_of_pos hp
  have b2 := Real.one_sub_inv_le_log_of_pos hp
  have e1 : 1 - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
  have e2 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [e1] at a2
  rw [e2] at b2
  have u1 : x / (1 + x) ≥ x - x ^ 2 := by
    rw [ge_iff_le, le_div_iff₀ hp]; nlinarith
  have u2 : -x / (1 - x) ≥ -x - 2 * x ^ 2 := by
    rw [ge_iff_le, le_div_iff₀ hm]; nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- For `0 < x ≤ 1/2`, `|log ((1 - x) / (1 + x))| ≤ 3 x`. -/
theorem abs_log_stackRatio_le {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) :
    |Real.log ((1 - x) / (1 + x))| ≤ 3 * x := by
  have := abs_log_stackRatio_add_le h0 h1
  have h2 : |Real.log ((1 - x) / (1 + x))| ≤ |Real.log ((1 - x) / (1 + x)) + 2 * x| + |2 * x| := by
    have := abs_sub (Real.log ((1 - x) / (1 + x)) + 2 * x) (2 * x)
    simpa using this
  rw [abs_of_pos (by linarith : (0 : ℝ) < 2 * x)] at h2
  nlinarith

/-- For `0 ≤ r < 1`, eventually `r ^ a ≤ 1/2`. -/
theorem eventually_pow_le_half {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∀ᶠ a : ℕ in atTop, r ^ a ≤ 1 / 2 :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).eventually (ge_mem_nhds (by norm_num))

/-- `log t_r(a) / r^a → −2`. -/
theorem tendsto_log_stackRatio_div {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Tendsto (fun a : ℕ => Real.log (stackRatio r a) / r ^ a) atTop (𝓝 (-2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun a : ℕ => 2 * r ^ a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_pow_le_half h0.le h1] with a ha
  have hx : 0 < r ^ a := pow_pos h0 a
  have hb := abs_log_stackRatio_add_le hx ha
  rw [Real.norm_eq_abs, stackRatio]
  have : Real.log ((1 - r ^ a) / (1 + r ^ a)) / r ^ a - -2 =
      (Real.log ((1 - r ^ a) / (1 + r ^ a)) + 2 * r ^ a) / r ^ a := by
    field_simp; ring
  rw [this, abs_div, abs_of_pos hx, div_le_iff₀ hx]
  nlinarith

/-- `log t_s(a) / r^a → 0` for `0 < s < r < 1`. -/
theorem tendsto_log_stackRatio_div_of_lt {s r : ℝ} (hs : 0 < s) (hsr : s < r) (hr : r < 1) :
    Tendsto (fun a : ℕ => Real.log (stackRatio s a) / r ^ a) atTop (𝓝 0) := by
  have hr0 : 0 < r := hs.trans hsr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq : 0 ≤ s / r := (div_pos hs hr0).le
  have hq1 : s / r < 1 := (div_lt_one hr0).mpr hsr
  have hz : Tendsto (fun a : ℕ => 3 * (s / r) ^ a) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_pow_le_half hs.le (hsr.trans hr)] with a ha
  have hx : 0 < s ^ a := pow_pos hs a
  have hra : 0 < r ^ a := pow_pos hr0 a
  have hb := abs_log_stackRatio_le hx ha
  rw [sub_zero, Real.norm_eq_abs, stackRatio, abs_div, abs_of_pos hra, div_le_iff₀ hra, div_pow,
    mul_assoc, div_mul_cancel₀ _ hra.ne']
  exact hb

/-- **Lemma 34.7, the linear relation**: for distinct `r_j ∈ (0, 1)`, a linear
relation `Σ_j c_j log t_{r_j}(a) = 0` holding for all `a ≥ 1` is trivial. -/
theorem eq_zero_of_logRelation {g : ℕ} (r : Fin g → ℝ) (hr : ∀ j, 0 < r j ∧ r j < 1)
    (hinj : Function.Injective r) (c : Fin g → ℝ)
    (hc : ∀ a : ℕ, 1 ≤ a → ∑ j, c j * Real.log (stackRatio (r j) a) = 0) : c = 0 := by
  classical
  by_contra hne
  have hJ : (Finset.univ.filter fun j => c j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image _ r hJ
  have hc0 : c j0 ≠ 0 := by simpa using hj0
  set r0 := r j0
  let ℓ : Fin g → ℝ := fun j => if j = j0 then -2 else 0
  have hterm : ∀ j, Tendsto (fun a : ℕ => c j * (Real.log (stackRatio (r j) a) / r0 ^ a)) atTop
      (𝓝 (c j * ℓ j)) := by
    intro j
    by_cases hcj : c j = 0
    · simp only [hcj, zero_mul]; exact tendsto_const_nhds
    refine Tendsto.const_mul _ ?_
    by_cases hj : j = j0
    · subst hj; simp only [ℓ, ↓reduceIte]
      exact tendsto_log_stackRatio_div (hr j).1 (hr j).2
    · simp only [ℓ, hj, ↓reduceIte]
      have hle : r j ≤ r0 := hmax j (by simpa using hcj)
      have hlt : r j < r0 := lt_of_le_of_ne hle fun e => hj (hinj e)
      exact tendsto_log_stackRatio_div_of_lt (hr j).1 hlt (hr j0).2
  have hsum := tendsto_finsetSum Finset.univ fun j _ => hterm j
  have hval : ∑ j, c j * ℓ j = -2 * c j0 := by
    simp only [ℓ, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hval] at hsum
  have hzero : Tendsto (fun a : ℕ => ∑ j, c j * (Real.log (stackRatio (r j) a) / r0 ^ a)) atTop
      (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with a ha
    have hra : 0 < r0 ^ a := pow_pos (hr j0).1 a
    have : ∑ j, c j * (Real.log (stackRatio (r j) a) / r0 ^ a) =
        (∑ j, c j * Real.log (stackRatio (r j) a)) / r0 ^ a := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, hc a ha, zero_div]
  have := tendsto_nhds_unique hsum hzero
  exact hc0 (by linarith)

/-- **Lemma 34.7, the choice of exponents**: for distinct `r_j ∈ (0, 1)` there
are `a_u ≥ 1` with `det (log t_{r_j}(a_u))_{u,j} ≠ 0`. -/
theorem exists_logDet_ne_zero {g : ℕ} (r : Fin g → ℝ) (hr : ∀ j, 0 < r j ∧ r j < 1)
    (hinj : Function.Injective r) :
    ∃ a : Fin g → ℕ, (∀ u, 1 ≤ a u) ∧
      (Matrix.of fun u j => Real.log (stackRatio (r j) (a u))).det ≠ 0 := by
  classical
  let v : ℕ → Fin g → ℝ := fun a j => Real.log (stackRatio (r j) (a + 1))
  have hspan : Submodule.span ℝ (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
      (lt_top_iff_ne_top.mpr hne) inferInstance
    let c : Fin g → ℝ := fun j => f (Pi.single j 1)
    have hfx : ∀ x : Fin g → ℝ, f x = ∑ j, c j * x j := by
      intro x
      conv_lhs => rw [show x = ∑ j, x j • (Pi.single j 1 : Fin g → ℝ) from by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, c]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hc : c = 0 := by
      apply eq_zero_of_logRelation r hr hinj c
      intro a ha
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hmem : v b ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨b, rfl⟩
      have : f (v b) = 0 := by
        have h' : f (v b) ∈ (Submodule.span ℝ (Set.range v)).map f := ⟨v b, hmem, rfl⟩
        rw [hmap] at h'
        exact (Submodule.mem_bot ℝ).mp h'
      rw [hfx] at this
      exact this
    apply hf
    refine LinearMap.ext fun x => ?_
    rw [hfx, hc]
    simp
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℝ v
  rw [hspan] at hsp
  let b := Module.Basis.mk hli (by rw [hsp])
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℝ (Fin g))
  let A : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun u j => v (a (e.symm u)) j
  have hA : LinearIndependent ℝ A.row := hli.comp e.symm e.symm.injective
  have hunit := Matrix.linearIndependent_row_iff_isUnit.mp hA
  refine ⟨fun u => a (e.symm u) + 1, fun u => Nat.le_add_left 1 _, ?_⟩
  exact (Matrix.isUnit_iff_isUnit_det A).mp hunit |>.ne_zero

end SymPlGH.Hardness.Ordinary.Chart
