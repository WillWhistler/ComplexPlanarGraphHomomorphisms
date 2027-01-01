module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinBoundaryPhase
public import SymPlGH.Problem.TwoSorted.TwoSortedWeightedGaugeValue
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCoupon

/-!
# Exact values of bipartite phase coupons

Independent base and coupon occurrence sets share the same vertices. The
moment exponent includes the full base degree and the coupon degree times
the coupon exponent.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

variable {F : Type*} [CommSemiring F]

/-- A sum over labels splits as a sum over classes of sums over their fibres. -/
theorem sum_class_fibres
    {U C L : Type*} [Fintype U] [Fintype C] [Fintype L] [DecidableEq U] [DecidableEq C]
    (classOf : L → C) (weight : U → L → F) (outer : (U → C) → F) :
    (∑ σ : U → L,
      outer (fun u => classOf (σ u)) * ∏ u, weight u (σ u)) =
      ∑ cls : U → C,
        outer cls * ∏ u : U,
          ∑ colour : L,
            if classOf colour = cls u then weight u colour else 0 := by
  classical
  let classify : (U → L) → (U → C) := fun σ u => classOf (σ u)
  have fibre (cls : U → C) :
      (∑ σ : {σ : U → L // classify σ = cls},
        ∏ u, weight u (σ.val u)) =
      ∏ u : U, ∑ colour : L,
        if classOf colour = cls u then weight u colour else 0 := by
    let e : {σ : U → L // classify σ = cls} ≃
        ((u : U) → {colour : L // classOf colour = cls u}) := {
      toFun := fun σ u => ⟨σ.val u, congrFun σ.property u⟩
      invFun := fun vals => ⟨fun u => (vals u).val, funext fun u => (vals u).property⟩
      left_inv := by intro σ; apply Subtype.ext; rfl
      right_inv := by intro vals; funext u; apply Subtype.ext; rfl
    }
    have heq (u : U) :
        (∑ colour : {colour : L // classOf colour = cls u},
          weight u colour.val) =
        ∑ colour : L,
          if classOf colour = cls u then weight u colour else 0 := by
      rw [← Finset.sum_subtype
        (Finset.univ.filter (fun colour : L => classOf colour = cls u))
        (by intro colour; simp) (weight u)]
      simp only [Finset.sum_filter]
    calc
      _ = ∑ vals : (u : U) → {colour : L // classOf colour = cls u},
          ∏ u, weight u (vals u).val := by
        apply Fintype.sum_equiv e
        intro σ
        rfl
      _ = ∏ u : U,
            ∑ colour : {colour : L // classOf colour = cls u},
              weight u colour.val := by
        rw [Fintype.prod_sum]
      _ = _ := by simp_rw [heq]
  calc
    _ = ∑ cls : U → C,
          ∑ σ : {σ : U → L // classify σ = cls},
            outer (classify σ.val) * ∏ u, weight u (σ.val u) := by
      exact (Fintype.sum_fiberwise classify
        (fun σ : U → L => outer (classify σ) * ∏ u, weight u (σ u))).symm
    _ = ∑ cls : U → C,
          ∑ σ : {σ : U → L // classify σ = cls},
            outer cls * ∏ u, weight u (σ.val u) := by
      apply Finset.sum_congr rfl
      intro cls _
      apply Finset.sum_congr rfl
      intro σ _
      rw [σ.property]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro cls _
      rw [← Finset.mul_sum, fibre cls]


/-- A supplied collection of ordinary B-edge occurrences and phase-coupon
    occurrences on the same ordered bipartite vertex set. -/
structure CouponIncidence (U V EB EC : Type*) where
  baseLeft : EB → U
  baseRight : EB → V
  couponLeft : EC → U
  couponRight : EC → V

namespace CouponIncidence

variable {U V EB EC : Type*}
  [Fintype U] [Fintype V] [Fintype EB] [Fintype EC]
  [DecidableEq U] [DecidableEq V]

noncomputable def incidenceDegree {E W : Type*} [Fintype E]
    (endpt : E → W) (w : W) : ℕ :=
  (Finset.univ.filter (fun e : E => endpt e = w)).card

/-- The base degree of a left vertex of a coupon incidence. -/
noncomputable def baseLeftDegree (G : CouponIncidence U V EB EC) (u : U) : ℕ :=
  incidenceDegree G.baseLeft u

/-- The base degree of a right vertex of a coupon incidence. -/
noncomputable def baseRightDegree (G : CouponIncidence U V EB EC) (v : V) : ℕ :=
  incidenceDegree G.baseRight v

/-- The coupon degree of a left vertex of a coupon incidence. -/
noncomputable def couponLeftDegree (G : CouponIncidence U V EB EC) (u : U) : ℕ :=
  incidenceDegree G.couponLeft u

/-- The coupon degree of a right vertex of a coupon incidence. -/
noncomputable def couponRightDegree (G : CouponIncidence U V EB EC) (v : V) : ℕ :=
  incidenceDegree G.couponRight v

private theorem phaseEdge_product
    {E D W : Type*} [Fintype E] [Fintype D] [Fintype W]
    {F : Type*} [CommSemiring F]
    (baseEnd : E → W) (couponEnd : D → W) (phase : W → F) (N : ℕ) :
    (∏ e : E, phase (baseEnd e)) *
      (∏ e : D, phase (couponEnd e) ^ N) =
    ∏ w : W, phase w ^
      (incidenceDegree baseEnd w + N * incidenceDegree couponEnd w) := by
  classical
  have hb := SymPlGH.TwoSorted.prod_weight_pow_fibreCount baseEnd phase
  have hc := SymPlGH.TwoSorted.prod_weight_pow_fibreCount
    couponEnd (fun w => phase w ^ N)
  rw [← hb, ← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  simp only [incidenceDegree, pow_add, pow_mul]

/-- Evaluate each ordinary occurrence and each coupon occurrence once. -/
noncomputable def value (G : CouponIncidence U V EB EC)
    {L R : Type*} [Fintype L] [Fintype R]
    (base coupon : L → R → F) : F :=
  ∑ a : U → L, ∑ b : V → R,
    (∏ e : EB, base (a (G.baseLeft e)) (b (G.baseRight e))) *
    (∏ e : EC, coupon (a (G.couponLeft e)) (b (G.couponRight e)))

/-- Evaluate the ordinary edges on classes with explicit unary moments. -/
noncomputable def weightedBaseValue (G : CouponIncidence U V EB EC)
    {L R : Type*} [Fintype L] [Fintype R]
    (core : L → R → F) (left : U → L → F) (right : V → R → F) : F :=
  ∑ a : U → L, ∑ b : V → R,
    (∏ e : EB, core (a (G.baseLeft e)) (b (G.baseRight e))) *
    (∏ u, left u (a u)) * (∏ v, right v (b v))

/-- Contract each complete fibre of twin colours. Coupon edges contribute
phase powers at both endpoints, including at vertices with base degree zero. -/
theorem value_eq_phasedMoments (G : CouponIncidence U V EB EC)
    {l r c d : ℕ}
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (leftPhase : Fin l → F) (rightPhase : Fin r → F)
    (core : Fin c → Fin d → F) (N : ℕ) :
    G.value
      (phasedBlock leftClass rightClass core leftPhase rightPhase)
      (fun a b => leftPhase a ^ N * rightPhase b ^ N) =
    G.weightedBaseValue core
      (fun u i => classMoment leftClass leftPhase i
        (G.baseLeftDegree u + N * G.couponLeftDegree u))
      (fun v j => classMoment rightClass rightPhase j
        (G.baseRightDegree v + N * G.couponRightDegree v)) := by
  classical
  let coreWeight (a : U → Fin c) (b : V → Fin d) :=
    ∏ e : EB, core (a (G.baseLeft e)) (b (G.baseRight e))
  let leftWeight (u : U) (a : Fin l) :=
    leftPhase a ^ (G.baseLeftDegree u + N * G.couponLeftDegree u)
  let rightWeight (v : V) (b : Fin r) :=
    rightPhase b ^ (G.baseRightDegree v + N * G.couponRightDegree v)
  let leftMoment (u : U) (i : Fin c) :=
    ∑ a : Fin l, if leftClass a = i then leftWeight u a else 0
  let rightMoment (v : V) (j : Fin d) :=
    ∑ b : Fin r, if rightClass b = j then rightWeight v b else 0
  calc
    _ = ∑ a : U → Fin l, ∑ b : V → Fin r,
        coreWeight (leftClass ∘ a) (rightClass ∘ b) *
          (∏ u, leftWeight u (a u)) * (∏ v, rightWeight v (b v)) := by
      unfold value
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      calc
        _ = coreWeight (leftClass ∘ a) (rightClass ∘ b) *
            ((∏ e : EB, leftPhase (a (G.baseLeft e))) *
              (∏ e : EC, leftPhase (a (G.couponLeft e)) ^ N)) *
            ((∏ e : EB, rightPhase (b (G.baseRight e))) *
              (∏ e : EC, rightPhase (b (G.couponRight e)) ^ N)) := by
          simp only [phasedBlock, Finset.prod_mul_distrib, coreWeight, Function.comp_apply]
          ac_rfl
        _ = _ := by
          have hleft := phaseEdge_product G.baseLeft G.couponLeft
            (fun u => leftPhase (a u)) N
          have hright := phaseEdge_product G.baseRight G.couponRight
            (fun v => rightPhase (b v)) N
          rw [hleft, hright]
          rfl
    _ = ∑ a : U → Fin l, ∑ cls : V → Fin d,
        coreWeight (leftClass ∘ a) cls *
          (∏ u, leftWeight u (a u)) * (∏ v, rightMoment v (cls v)) := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [Function.comp_def, rightMoment] using
        (sum_class_fibres (U := V) rightClass rightWeight
          (fun cls => coreWeight (leftClass ∘ a) cls * ∏ u, leftWeight u (a u)))
    _ = ∑ cls : V → Fin d, ∑ a : U → Fin l,
        coreWeight (leftClass ∘ a) cls *
          (∏ u, leftWeight u (a u)) * (∏ v, rightMoment v (cls v)) := Finset.sum_comm
    _ = ∑ cls : V → Fin d, ∑ a : U → Fin c,
        coreWeight a cls *
          (∏ u, leftMoment u (a u)) * (∏ v, rightMoment v (cls v)) := by
      apply Finset.sum_congr rfl
      intro cls _
      calc
        _ = ∑ a : U → Fin l, (coreWeight (leftClass ∘ a) cls * ∏ v, rightMoment v (cls v)) *
            ∏ u, leftWeight u (a u) := by
          apply Finset.sum_congr rfl
          intro a _
          exact mul_right_comm _ _ _
        _ = ∑ a : U → Fin c, (coreWeight a cls * ∏ v, rightMoment v (cls v)) *
            ∏ u, leftMoment u (a u) := by
          simpa only [Function.comp_def, leftMoment] using
            (sum_class_fibres (U := U) leftClass leftWeight
              (fun a => coreWeight a cls * ∏ v, rightMoment v (cls v)))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact mul_right_comm _ _ _
    _ = _ := Finset.sum_comm

end CouponIncidence

/-- A period of every colour phase is a period of all class moments. -/
theorem classMoment_eq_of_modEq
    {colours classes : ℕ} (classOf : Fin colours → Fin classes)
    (phase : Fin colours → F) (h : ℕ) (periodic : ∀ a, phase a ^ h = 1)
    {left right : ℕ} (congruent : left % h = right % h) (i : Fin classes) :
    classMoment classOf phase i left = classMoment classOf phase i right := by
  have reduced (n : ℕ) : classMoment classOf phase i n = classMoment classOf phase i (n % h) := by
    calc
      _ = classMoment classOf phase i (n % h + h * (n / h)) :=
        congrArg (classMoment classOf phase i) (Nat.mod_add_div n h).symm
      _ = _ := classMoment_degree_add_of_order_dvd classOf phase h _ _ periodic ⟨n / h, rfl⟩ i
  rw [reduced left, reduced right, congruent]

namespace CouponIncidence

variable {U V EB EC : Type*}
  [Fintype U] [Fintype V] [Fintype EB] [Fintype EC]
  [DecidableEq U] [DecidableEq V]

/-- Once the coupon multiplicities match every desired residue modulo the
twin phase period, the query value is exactly the completed moment value. -/
theorem value_eq_completedMoments (G : CouponIncidence U V EB EC)
    {l r c d : ℕ}
    (leftClass : Fin l → Fin c) (rightClass : Fin r → Fin d)
    (leftPhase : Fin l → F) (rightPhase : Fin r → F)
    (core : Fin c → Fin d → F) (N h : ℕ)
    (leftPeriodic : ∀ a, leftPhase a ^ h = 1)
    (rightPeriodic : ∀ b, rightPhase b ^ h = 1)
    (leftResidue : U → ℕ) (rightResidue : V → ℕ)
    (leftCongruent : ∀ u,
      (G.baseLeftDegree u + N * G.couponLeftDegree u) % h = leftResidue u % h)
    (rightCongruent : ∀ v,
      (G.baseRightDegree v + N * G.couponRightDegree v) % h = rightResidue v % h) :
    G.value
      (phasedBlock leftClass rightClass core leftPhase rightPhase)
      (fun a b => leftPhase a ^ N * rightPhase b ^ N) =
    G.weightedBaseValue core
      (fun u i => classMoment leftClass leftPhase i (leftResidue u))
      (fun v j => classMoment rightClass rightPhase j (rightResidue v)) := by
  rw [value_eq_phasedMoments]
  congr 1
  · funext u i
    exact classMoment_eq_of_modEq leftClass leftPhase h leftPeriodic (leftCongruent u) i
  · funext v j
    exact classMoment_eq_of_modEq rightClass rightPhase h rightPeriodic (rightCongruent v) j

end CouponIncidence

end SymPlGH.TwoSorted

/-!
# Degree completion of the original phased block

The original graph maps to the same graph with the degree residue at
each vertex. The oracle uses the exact unnormalized twin moments.
-/

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- Completing each site at its original degree preserves the value. -/
theorem bareValue_eq_degreeCompletion (input : PlaneInput) :
    bareValue D.originalPresentation input =
      singleResidueValue D.completedPalette (D.degreeInput input) := by
  classical
  let g := input.val
  let valid := Classical.choose input.property
  let G : CouponIncidence (Fin g.leftVertices) (Fin g.rightVertices) (Fin g.edges.length) Empty :=
    { baseLeft := fun e => ⟨(g.edges.get e).1, (valid e).1⟩
      baseRight := fun e => ⟨(g.edges.get e).2, (valid e).2⟩
      couponLeft := Empty.elim
      couponRight := Empty.elim }
  have hleft (v : Fin g.leftVertices) : G.baseLeftDegree v = g.leftDegree v := by
    unfold CouponIncidence.baseLeftDegree CouponIncidence.incidenceDegree GraphCode.leftDegree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext_iff
  have hright (v : Fin g.rightVertices) : G.baseRightDegree v = g.rightDegree v := by
    unfold CouponIncidence.baseRightDegree CouponIncidence.incidenceDegree GraphCode.rightDegree
    apply congrArg Finset.card
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.ext_iff
  have hcLeft (v : Fin g.leftVertices) : G.couponLeftDegree v = 0 := by
    simp [CouponIncidence.couponLeftDegree, CouponIncidence.incidenceDegree]
  have hcRight (v : Fin g.rightVertices) : G.couponRightDegree v = 0 := by
    simp [CouponIncidence.couponRightDegree, CouponIncidence.incidenceDegree]
  have hmoment := G.value_eq_completedMoments D.leftClass D.rightClass D.leftPhase
    D.rightPhase D.core D.couponExponent D.period D.leftPhase_pow D.rightPhase_pow
    (fun v => g.leftDegree v % D.period) (fun v => g.rightDegree v % D.period)
    (by intro v; rw [hleft v, hcLeft v, Nat.mul_zero, Nat.add_zero, Nat.mod_mod])
    (by intro v; rw [hright v, hcRight v, Nat.mul_zero, Nat.add_zero, Nat.mod_mod])
  have completed : singleResidueValue D.completedPalette (D.degreeInput input) =
      G.weightedBaseValue D.core
        (fun u i => classMoment D.leftClass D.leftPhase i (g.leftDegree u % D.period))
        (fun v j => classMoment D.rightClass D.rightPhase j (g.rightDegree v % D.period)) := by
    have h := D.completedValue_eq_moments (D.degreeInput input)
    simp only [D.degreeInput_graph, D.degreeInput_leftResidue, D.degreeInput_rightResidue] at h
    unfold GraphCode.weightedBaseValue at h
    unfold CouponIncidence.weightedBaseValue
    exact h
  have original : bareValue D.originalPresentation input =
      G.value (phasedBlock D.leftClass D.rightClass D.core D.leftPhase D.rightPhase)
        (fun a b => D.leftPhase a ^ D.couponExponent * D.rightPhase b ^ D.couponExponent) := by
    unfold bareValue CouponIncidence.value
    simp only [Fintype.prod_empty, mul_one]
    rfl
  exact original.trans (hmoment.trans completed.symm)

/-- One paid mark row per vertex, followed by the unchanged exact answer. -/
def degreeCompletionFiniteQuery :
    StructuredFiniteQuery publicInputBits (singleResidueBits D.completedPalette)
      (valueBitEncoding field.toValueCodecPresentation)
      (valueBitEncoding field.toValueCodecPresentation)
      (bareValue D.originalPresentation) (singleResidueValue D.completedPalette) := by
  let reduction : ProgramRecovery publicInputBits (singleResidueBits D.completedPalette)
      (valueBitEncoding field.toValueCodecPresentation)
      (valueBitEncoding field.toValueCodecPresentation)
      (bareValue D.originalPresentation) (singleResidueValue D.completedPalette) :=
    { transformProgram := D.degreeInputProgram
      recoverProgram := projectSecond publicInputBits (valueBitEncoding field.toValueCodecPresentation)
      correct := by
        intro input
        change singleResidueValue D.completedPalette (D.degreeInputProgram.run input) =
          bareValue D.originalPresentation input
        rw [D.degreeInputProgram_run]
        exact (D.bareValue_eq_degreeCompletion input).symm }
  exact reduction.toStructuredFiniteQuery 0

end SymPlGH.TwoSorted.TwinPhaseCompletionData

/-!
# Literal edge flags and the completed moment value

An ordinary edge keeps its original occurrence in the base projection.
Flagged coupon edges change the moment exponents on the same vertices.
-/

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators

namespace FlaggedPlaneInput

end FlaggedPlaneInput

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

end SymPlGH.TwoSorted.TwinPhaseCompletionData

/-!
# Counted coupons on an ordinary support graph

Each unflagged slot keeps its base edge. Either flag permits selected
coupon copies at the same endpoints.
-/

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped BigOperators

namespace FlaggedPlaneInput

end FlaggedPlaneInput

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
