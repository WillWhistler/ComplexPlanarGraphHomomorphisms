module

public import SymPlGH.Core.ZModMultipleEmbedding
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedResidueCharge
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedGaugePeriodicSelector
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Coupon incidence demands

A legal completed residue differs from the original incidence degree
by a multiple of the gcd grade. Dividing that difference by the gcd
and inverting the reduced coupon exponent gives the demanded number of
coupon incidences modulo the reduced phase period. Zero total charge
makes the two sums of demands agree.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH
open SymPlGH.Complexity.Structured
open scoped BigOperators

variable {field : ExactFieldPresentation} {l r c d : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

/-- The coupon modulus: the period divided by the grade order. -/
def couponModulus : ℕ := D.period / D.gradeOrder

/-- The grade order times the coupon modulus is the period. -/
theorem gradeOrder_mul_couponModulus : D.gradeOrder * D.couponModulus = D.period :=
  Nat.mul_div_cancel' D.gradeOrder_dvd_period

/-- The coupon modulus is positive. -/
theorem couponModulus_pos : 0 < D.couponModulus := by
  apply Nat.pos_of_ne_zero
  intro h
  have hp := D.gradeOrder_mul_couponModulus
  rw [h, mul_zero] at hp
  exact (Nat.ne_of_gt D.period_pos) hp.symm

abbrev gradeMultiple : ZMod D.couponModulus →+ ZMod D.period :=
  Core.zmodMultiple D.gradeOrder_mul_couponModulus

def reducedCouponUnit : (ZMod D.couponModulus)ˣ :=
  ZMod.unitOfCoprime (D.couponExponent / D.gradeOrder)
    (Nat.coprime_div_gcd_div_gcd D.gradeOrder_pos)

/-- Each count contributes the original coupon exponent of phase. -/
def couponCountMap : ZMod D.couponModulus →+ ZMod D.period :=
  D.gradeMultiple.comp (AddMonoidHom.mulLeft (D.reducedCouponUnit : ZMod D.couponModulus))

/-- The coupon count map is injective. -/
theorem couponCountMap_injective : Function.Injective D.couponCountMap := by
  intro a b h
  have hab : (D.reducedCouponUnit : ZMod D.couponModulus) * a =
      (D.reducedCouponUnit : ZMod D.couponModulus) * b := Core.zmodMultiple_injective
    D.gradeOrder_mul_couponModulus D.gradeOrder_pos D.couponModulus_pos h
  have h' := congrArg (fun x => (↑D.reducedCouponUnit⁻¹ : ZMod D.couponModulus) * x) hab
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using h'

/-- Unique required count modulo the reduced period for each admissible
degree and target residue. -/
def requiredCouponCount (target : Fin D.period) (degree : ℕ) : ZMod D.couponModulus :=
  (↑D.reducedCouponUnit⁻¹ : ZMod D.couponModulus) *
    (((target.val : ZMod D.period) - degree).val / D.gradeOrder : ℕ)

/-- The required coupon count covers the residue difference. -/
theorem couponCountMap_required (target : Fin D.period) (degree : ℕ)
    (hgrade : target.val % D.gradeOrder = degree % D.gradeOrder) :
    D.couponCountMap (D.requiredCouponCount target degree) = (target.val : ZMod D.period) - degree := by
  let difference : ZMod D.period := (target.val : ZMod D.period) - degree
  change D.gradeMultiple
    ((D.reducedCouponUnit : ZMod D.couponModulus) *
      ((↑D.reducedCouponUnit⁻¹ : ZMod D.couponModulus) *
        (difference.val / D.gradeOrder : ℕ))) = difference
  rw [← mul_assoc, Units.mul_inv, one_mul]
  exact Core.zmodMultiple_divDifference D.gradeOrder_mul_couponModulus D.period_pos _ _ hgrade

/-- The required coupon count depends on the degree modulo the period. -/
theorem requiredCouponCount_degree_mod (target : Fin D.period) (degree : ℕ) :
    D.requiredCouponCount target (degree % D.period) = D.requiredCouponCount target degree := by
  simp only [requiredCouponCount, ZMod.natCast_mod]

/-- The two incidence demand lists have equal sums on a charge-zero
completed graph, before a particular coupon-support graph is chosen. -/
theorem requiredCouponCount_balanced (input : D.CompletedInput) (hcharge : D.charge input = 0) :
    (∑ v : Fin input.val.graph.val.leftVertices,
      D.requiredCouponCount (D.leftResidue input v) (input.val.graph.val.leftDegree v)) =
    (∑ v : Fin input.val.graph.val.rightVertices,
      D.requiredCouponCount (D.rightResidue input v) (input.val.graph.val.rightDegree v)) := by
  apply D.couponCountMap_injective
  rw [map_sum, map_sum]
  have hl (v : Fin input.val.graph.val.leftVertices) :=
    D.couponCountMap_required (D.leftResidue input v) _ (D.leftResidue_grade input v)
  have hr (v : Fin input.val.graph.val.rightVertices) :=
    D.couponCountMap_required (D.rightResidue input v) _ (D.rightResidue_grade input v)
  simp_rw [hl, hr]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  let graph := input.val.graph.val
  let valid : graph.Valid := Classical.choose input.val.graph.property
  have hleft :
      (∑ v : Fin graph.leftVertices, (graph.leftDegree v : ZMod D.period)) =
        (graph.edges.length : ZMod D.period) := by
    rw [← Nat.cast_sum, graph.sum_leftDegree valid]
  have hright :
      (∑ v : Fin graph.rightVertices, (graph.rightDegree v : ZMod D.period)) =
        (graph.edges.length : ZMod D.period) := by
    rw [← Nat.cast_sum, graph.sum_rightDegree valid]
  rw [hleft, hright]
  exact congrArg (fun x : ZMod D.period => x - graph.edges.length)
    (sub_eq_zero.mp hcharge)

def demandLabel (degree residue : ℕ) : ℕ :=
  periodicFieldLabel D.period D.period
    (fun i j => (D.requiredCouponCount j i.val).val) degree residue

theorem demandLabel_eq (degree : ℕ) (residue : Fin D.period) :
    D.demandLabel degree residue.val = (D.requiredCouponCount residue degree).val := by
  rw [demandLabel, periodicFieldLabel_fin D.period D.period D.period_pos]
  exact congrArg ZMod.val (D.requiredCouponCount_degree_mod residue degree)

abbrev NatBits_twoSortedTwinCouponDemands := natBitEncoding
abbrev RowBits_twoSortedTwinCouponDemands := listBitEncoding NatBits_twoSortedTwinCouponDemands
abbrev RowsBits_twoSortedTwinCouponDemands := listBitEncoding RowBits_twoSortedTwinCouponDemands

theorem flatten_singleton_rows {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn fun i => [f i]).flatten = List.ofFn f := by
  have h : List.ofFn (fun i => [f i]) = (List.ofFn f).map (fun x => [x]) := by
    rw [List.map_ofFn]
    rfl
  rw [h, List.flatten_eq_flatMap, List.flatMap_map]
  exact List.flatMap_singleton' _

set_option backward.isDefEq.respectTransparency false in
/-- The literal residue word and the base incidence list pay for every
entry in the two integer demand rows. In particular, the writer emits
one entry for each isolated vertex. -/
def couponDemandProgram :
    Program D.CompletedInput (List ℕ × List ℕ)
      (singleResidueBits D.completedPalette) (prodBitEncoding RowBits_twoSortedTwinCouponDemands RowBits_twoSortedTwinCouponDemands) := by
  let hlabel := periodicFieldLabel_fp D.period D.period
    (fun i j => (D.requiredCouponCount j i.val).val)
  let mapped := ((degreeMappedRecordProgram D.demandLabel D.demandLabel hlabel hlabel).comp
    (fieldedCanonicalRecordProgram D.completedPresentation)).restrictInput
      (predicate := D.completedPalette.SingleLaw)
  let rows := (projectSecond publicInputBits (prodBitEncoding RowsBits_twoSortedTwinCouponDemands RowsBits_twoSortedTwinCouponDemands)).comp mapped
  let flatten := flattenFramedList NatBits_twoSortedTwinCouponDemands
  let raw := (flatten.parallel flatten).comp rows
  exact raw.transport
    (fun input =>
      (List.ofFn fun v => (D.requiredCouponCount (D.leftResidue input v)
        (input.val.graph.val.leftDegree v)).val,
       List.ofFn fun v => (D.requiredCouponCount (D.rightResidue input v)
        (input.val.graph.val.rightDegree v)).val))
    (fun input => by
      have hrecord : mapped.run input =
          (input.val.graph,
            (List.ofFn fun v => [(D.requiredCouponCount (D.leftResidue input v)
              (input.val.graph.val.leftDegree v)).val],
             List.ofFn fun v => [(D.requiredCouponCount (D.rightResidue input v)
              (input.val.graph.val.rightDegree v)).val])) := by
        change (degreeMappedRecordProgram D.demandLabel D.demandLabel hlabel hlabel).run
          ((fieldedCanonicalRecordProgram D.completedPresentation).run input.val) = _
        rw [fieldedCanonicalRecordProgram_run, degreeMappedRecordProgram_run,
          D.completed_publicRecord input]
        rw [GraphCode.leftIncidenceRows_eq_ofFn, GraphCode.rightIncidenceRows_eq_ofFn]
        simp only [degreeMappedMarkRows_ofFn, List.map_singleton, demandLabel_eq]
      change ((mapped.run input).2.1.flatten, (mapped.run input).2.2.flatten) = _
      rw [hrecord]
      exact Prod.ext (flatten_singleton_rows _) (flatten_singleton_rows _))

/-- The coupon demand program lists the required coupon counts of the left and right vertices. -/
@[simp] theorem couponDemandProgram_run (input : D.CompletedInput) :
    D.couponDemandProgram.run input =
      (List.ofFn fun v => (D.requiredCouponCount (D.leftResidue input v)
        (input.val.graph.val.leftDegree v)).val,
       List.ofFn fun v => (D.requiredCouponCount (D.rightResidue input v)
        (input.val.graph.val.rightDegree v)).val) := rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
