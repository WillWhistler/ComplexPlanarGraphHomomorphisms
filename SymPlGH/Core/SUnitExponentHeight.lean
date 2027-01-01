module

public import SymPlGH.Core.Finite.FiniteSUnitEquationHeight
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Algebra.Order.Monoid.Canonical.Basic
public import Mathlib.Algebra.Order.Ring.Interval
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.GroupTheory.QuotientGroup.ModEq
public import Mathlib.LinearAlgebra.Countable
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Embedding
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.Filter.AtTopBot.ModEq
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.ENNReal
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Group.Compact
public import Mathlib.Topology.Algebra.Module.Simple
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.Algebra.SeparationQuotient.FiniteDimensional
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.Order.AtTopBotIxx
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Topology.WithTopology

/-!
# A height bound for the integer coordinates of an S-unit

Local absolute values give a discrete additive image of the units.
For a fixed independent system, the inverse coordinates on its real
span are bounded. A torsion factor disappears from the logarithms.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open scoped BigOperators NumberField

noncomputable section

private theorem discrete_intSpan_of_normGap {E ι : Type*} [NormedAddCommGroup E] [Fintype ι]
    (v : ι → E) (c : ℝ) (positive : 0 < c)
    (gap : ∀ b : ι → ℤ, (∑ i, b i • v i) ≠ 0 → c ≤ ‖∑ i, b i • v i‖) :
    DiscreteTopology (Submodule.span ℤ (Set.range v)) := by
  let L := Submodule.span ℤ (Set.range v)
  rw [discreteTopology_iff_isOpen_singleton_zero]
  have ball : Metric.ball (0 : L) c = {0} := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
    change ‖(x : E)‖ < c ↔ x = 0
    constructor
    · intro close
      by_contra nonzero
      obtain ⟨b, h⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp x.property
      have live : (x : E) ≠ 0 := fun hz => nonzero (Subtype.ext hz)
      exact (not_lt_of_ge (h ▸ gap b (fun zero => live (h.symm.trans zero)))) close
    · rintro rfl
      simpa using positive
  rw [← ball]
  exact Metric.isOpen_ball

private theorem exists_integerCoordinate_bound {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] (v : ι → E)
    (ints : LinearIndependent ℤ v) (discrete : DiscreteTopology (Submodule.span ℤ (Set.range v))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ι → ℤ) (i : ι), |(b i : ℝ)| ≤ C * ‖∑ j, b j • v j‖ := by
  classical
  have reals : LinearIndependent ℝ v := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Real.finrank_eq_int_finrank_of_discrete discrete]
    exact (finrank_span_eq_card ints).symm
  let B := Module.Basis.span reals
  let coords : Submodule.span ℝ (Set.range v) →L[ℝ] (ι → ℝ) :=
    B.equivFun.toLinearMap.toContinuousLinearMap
  let C := max ‖coords‖ 1
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro b i
  let x := B.equivFun.symm (fun j => (b j : ℝ))
  have read : coords x = fun j => (b j : ℝ) := B.equivFun.apply_symm_apply _
  have value : (x : E) = ∑ j, b j • v j := by
    simp only [x, Module.Basis.equivFun_symm_apply, Submodule.coe_sum,
      B, Module.Basis.span_apply, Int.cast_smul_eq_zsmul]
    exact Finset.sum_congr rfl (fun _ _ => rfl)
  change ‖(b i : ℝ)‖ ≤ C * ‖∑ j, b j • v j‖
  calc
    _ = ‖coords x i‖ := congrArg (fun w : ι → ℝ => ‖w i‖) read.symm
    _ ≤ ‖coords x‖ := norm_le_pi_norm _ _
    _ ≤ ‖coords‖ * ‖x‖ := coords.le_opNorm x
    _ ≤ _ := by
      change ‖coords‖ * ‖(x : E)‖ ≤ _
      rw [value]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

variable (K : Type*) [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)

local notation "G" => S.unit K
local notation "T" => Set.Finite.toFinset (finitePlacesOver_finite K S hS)
local notation "Places" => (NumberField.InfinitePlace K ⊕ ↥T)

private def sUnitLog : Additive G →+ (Places → ℝ) where
  toFun u := Sum.elim (fun w : NumberField.InfinitePlace K =>
    (w.mult : ℝ) * Real.log (w (u.toMul.val : K))) (fun w : ↥T => Real.log (w.val (u.toMul.val : K)))
  map_zero' := by
    funext i
    cases i <;> simp
  map_add' u v := by
    funext i
    cases i with
    | inl w =>
      change (w.mult : ℝ) * Real.log (w ((u.toMul.val : K) * (v.toMul.val : K))) = _
      rw [map_mul, Real.log_mul (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero u.toMul.val)).ne'
        (NumberField.InfinitePlace.pos_iff.mpr (Units.ne_zero v.toMul.val)).ne']
      exact mul_add ..
    | inr w =>
      change Real.log (w.val ((u.toMul.val : K) * (v.toMul.val : K))) = _
      rw [map_mul, Real.log_mul (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero u.toMul.val)).ne'
        (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero v.toMul.val)).ne']
      rfl

private theorem sUnitLog_sum_norm (u : G) :
    (∑ i : Places, ‖sUnitLog K S hS (Additive.ofMul u) i‖) = 2 * Height.logHeight₁ (u.val : K) := by
  classical
  rw [Fintype.sum_sum_type, sUnit_logHeight_eq_half_sum_abs_logs K S hS u.val u.property]
  have weight (w : NumberField.InfinitePlace K) : |(w.mult : ℝ)| = w.mult :=
    abs_of_nonneg (Nat.cast_nonneg _)
  simp only [sUnitLog, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sum.elim_inl, Sum.elim_inr, toMul_ofMul,
    Real.norm_eq_abs, abs_mul, weight]
  rw [Finset.sum_coe_sort T (fun w => |Real.log (w (u.val : K))|)]
  ring

private theorem sUnitLog_norm_le (u : G) :
    ‖sUnitLog K S hS (Additive.ofMul u)‖ ≤ 2 * Height.logHeight₁ (u.val : K) := by
  rw [← sUnitLog_sum_norm K S hS]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)

private theorem logHeight_le_sUnitLog (u : G) :
    Height.logHeight₁ (u.val : K) ≤ (Fintype.card Places : ℝ) * ‖sUnitLog K S hS (Additive.ofMul u)‖ := by
  calc
    _ ≤ 2 * Height.logHeight₁ (u.val : K) := by
      linarith [Height.zero_le_logHeight₁ (u.val : K)]
    _ = ∑ i : Places, ‖sUnitLog K S hS (Additive.ofMul u) i‖ := (sUnitLog_sum_norm K S hS u).symm
    _ ≤ _ := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_le_pi_norm (sUnitLog K S hS (Additive.ofMul u)) i)

include hS in
/-- The integer exponents in an independent system of S-units are bounded
linearly by the logarithmic height of its product, even with a torsion factor. -/
theorem exists_sUnit_exponent_le_logHeight {ι : Type*} [Fintype ι]
    (g : ι → G)
    (independent : ∀ b : ι → ℤ, IsOfFinOrder (((∏ i, g i ^ b i : G).val) : K) → b = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ι → ℤ) (u : G), IsOfFinOrder (u.val : K) → ∀ i : ι,
      |(b i : ℝ)| ≤ C * Height.logHeight₁ (((u * ∏ j, g j ^ b j : G).val) : K) := by
  classical
  let L := sUnitLog K S hS
  let v (i : ι) := L (Additive.ofMul (g i))
  have logarithm (b : ι → ℤ) : L (Additive.ofMul (∏ i, g i ^ b i)) = ∑ i, b i • v i := by
    simp only [ofMul_prod, map_sum, ofMul_zpow, map_zsmul, v]
  have torsion_iff (u : G) : L (Additive.ofMul u) = 0 ↔ IsOfFinOrder (u.val : K) := by
    rw [← logHeight_eq_zero_iff_finiteOrder K (u.val : K) (Units.ne_zero u.val)]
    constructor
    · intro zero
      have h := logHeight_le_sUnitLog K S hS u
      change Height.logHeight₁ (u.val : K) ≤ _ * ‖L (Additive.ofMul u)‖ at h
      rw [zero, norm_zero, mul_zero] at h
      exact le_antisymm h (Height.zero_le_logHeight₁ _)
    · intro zero
      have h := sUnitLog_norm_le K S hS u
      change ‖L (Additive.ofMul u)‖ ≤ _ at h
      rw [zero, mul_zero, norm_le_zero_iff] at h
      exact h
  have intIndependent : LinearIndependent ℤ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro b h i
    have finite_order := (torsion_iff (∏ j, g j ^ b j)).mp ((logarithm b).trans h)
    exact congrFun (independent b finite_order) i
  obtain ⟨c, positive, gap⟩ := exists_positive_logHeight_gap K
  have bound (b : ι → ℤ) (nz : (∑ i, b i • v i) ≠ 0) :
      c / ((Fintype.card Places : ℝ) + 1) ≤ ‖∑ i, b i • v i‖ := by
    let value : G := ∏ i, g i ^ b i
    have nontorsion : ¬ IsOfFinOrder (value.val : K) := fun h =>
      nz ((logarithm b).symm.trans ((torsion_iff value).mpr h))
    have below := (gap (value.val : K) (Units.ne_zero value.val) nontorsion).trans
      (logHeight_le_sUnitLog K S hS value)
    change c ≤ (Fintype.card Places : ℝ) * ‖L (Additive.ofMul value)‖ at below
    rw [logarithm b] at below
    apply (div_le_iff₀ (by positivity : 0 < (Fintype.card Places : ℝ) + 1)).mpr
    linarith [norm_nonneg (∑ i, b i • v i)]
  have discrete := discrete_intSpan_of_normGap v _ (div_pos positive (by positivity)) bound
  obtain ⟨C, cPositive, coordinates⟩ := exists_integerCoordinate_bound v intIndependent discrete
  refine ⟨2 * C, by positivity, ?_⟩
  intro b u hTorsion i
  let value : G := u * ∏ j, g j ^ b j
  have conversion : L (Additive.ofMul value) = ∑ j, b j • v j := by
    change L (Additive.ofMul u + Additive.ofMul (∏ j, g j ^ b j)) = _
    rw [map_add, (torsion_iff u).mpr hTorsion, zero_add, logarithm]
  calc
    _ ≤ C * ‖∑ j, b j • v j‖ := coordinates b i
    _ = C * ‖L (Additive.ofMul value)‖ := by rw [conversion]
    _ ≤ C * (2 * Height.logHeight₁ (value.val : K)) :=
      mul_le_mul_of_nonneg_left (sUnitLog_norm_le K S hS value) cPositive.le
    _ = _ := by ring

end
end SymPlGH.UnitEquation
