module

public import SymPlGH.Problem.BoundaryFrameCoefficientExtension
public import SymPlGH.Problem.Native.NativePowerRays
public import SymPlGH.Problem.TwoSorted.TwoSortedDegreeBoundaryMoments

/-!
# Native tensors of a uniform powered quotient

The large graph keeps the quotient graph's edges and ports. At
the period degree, each interior class moment is the uniform
class size. Arbitrary exposed degrees retain their actual
boundary phases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Classical

private theorem classMoment_eq_uniform_count {F : Type*} [Field F]
    {a b : ℕ}
    (classOf : Fin a → Fin b) (phase : Fin a → F) (period degree count : ℕ)
    (torsion : ∀ x, phase x ^ period = 1) (divides : period ∣ degree)
    (x : Fin b) (size : Nat.card {y // classOf y = x} = count) :
    classMoment classOf phase x degree = (count : F) := by
  have powers (y : Fin a) : phase y ^ degree = 1 := by
    obtain ⟨t, rfl⟩ := divides
    rw [pow_mul, torsion, one_pow]
  unfold classMoment
  simp only [powers, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, size]

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d n : ℕ}
variable (D : TwinPhaseCompletionData F l r c d) {word : Fin n → Bool}

/-- The quotient has no marked fields, and each interior vertex
uses a degree divisible by the phase period. -/
def unmarkedQuotientPalette : ResiduePalette (unmarkedPresentation F D.core) :=
  unmarkedResiduePalette F D.core D.period D.period D.period_pos D.period_pos

theorem quotient_leftDegree_dvd
    (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word)
    (v : Fin G.input.graph.val.leftVertices) (interior : Sum.inl v ∉ Set.range G.ports) :
    D.period ∣ G.input.graph.val.leftDegree v := by
  have law := G.legal.1 v interior
  rw [unmarked_leftMarks_nil F D.core, List.map_nil, List.sum_nil, Nat.zero_mod] at law
  exact Nat.dvd_of_mod_eq_zero law.symm

theorem quotient_rightDegree_dvd
    (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word)
    (v : Fin G.input.graph.val.rightVertices) (interior : Sum.inr v ∉ Set.range G.ports) :
    D.period ∣ G.input.graph.val.rightDegree v := by
  have law := G.legal.2 v interior
  rw [unmarked_rightMarks_nil F D.core, List.map_nil, List.sum_nil, Nat.zero_mod] at law
  exact Nat.dvd_of_mod_eq_zero law.symm

/-- The same unmarked plane graph is an actual representative
gadget whenever the physical moduli divide the quotient period. -/
def liftUnmarkedQuotient (R : ResiduePalette D.originalPresentation)
    (left : R.leftOrder ∣ D.period) (right : R.rightOrder ∣ D.period)
    (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word) : ResidueBoundaryGadget R word where
  input := noFieldsInput D.originalPresentation G.input.graph
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := by
    constructor
    · intro v interior
      change 0 % R.leftOrder = G.input.graph.val.leftDegree v % R.leftOrder
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (left.trans (D.quotient_leftDegree_dvd G v interior))]
    · intro v interior
      change 0 % R.rightOrder = G.input.graph.val.rightDegree v % R.rightOrder
      rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd (right.trans (D.quotient_rightDegree_dvd G v interior))]

/-- The same physical graph in the residue law of modulus one,
used to read the established boundary phase gauge. -/
def bareLiftUnmarkedQuotient (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word) :
    ResidueBoundaryGadget D.bareBoundaryPalette word :=
  D.liftUnmarkedQuotient D.bareBoundaryPalette (one_dvd _) (one_dvd _) G

/-- Multiply the left and right interior twin counts. They do
not depend on the assigned port colours. -/
def quotientTwinScalar (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word)
    (leftCount rightCount : ℕ) : F.K :=
  (∏ v : Fin G.input.graph.val.leftVertices,
    if Sum.inl v ∈ Set.range G.ports then 1 else (leftCount : F.K)) *
  ∏ v : Fin G.input.graph.val.rightVertices,
    if Sum.inr v ∈ Set.range G.ports then 1 else (rightCount : F.K)

/-- The quotient twin scalar is nonzero for positive left and right counts. -/
theorem quotientTwinScalar_ne_zero (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word)
    {leftCount rightCount : ℕ} (left : 0 < leftCount) (right : 0 < rightCount) :
    D.quotientTwinScalar G leftCount rightCount ≠ 0 := by
  let _ : NumberField F.K := F.numberField
  unfold quotientTwinScalar
  apply mul_ne_zero
  · exact Finset.prod_ne_zero_iff.mpr (by
      intro v _
      split_ifs
      · exact one_ne_zero
      · exact Nat.cast_ne_zero.mpr left.ne')
  · exact Finset.prod_ne_zero_iff.mpr (by
      intro v _
      split_ifs
      · exact one_ne_zero
      · exact Nat.cast_ne_zero.mpr right.ne')

private theorem weightedBaseValue_scale_pinWeights (g : GraphCode) (valid : g.Valid)
    (leftPin : Fin g.leftVertices → Option (Fin c)) (rightPin : Fin g.rightVertices → Option (Fin d))
    (leftScale : Fin g.leftVertices → F.K) (rightScale : Fin g.rightVertices → F.K) :
    g.weightedBaseValue valid D.core
      (fun v x => leftScale v * pinIndicator (leftPin v) x)
      (fun v y => rightScale v * pinIndicator (rightPin v) y) =
      ((∏ v, leftScale v) * ∏ v, rightScale v) *
        g.weightedBaseValue valid D.core
          (fun v x => pinIndicator (leftPin v) x) (fun v y => pinIndicator (rightPin v) y) := by
  unfold GraphCode.weightedBaseValue
  simp only [Finset.mul_sum, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The physical representative read of the quotient tensor. The
boundary phase retains the degree residue of every exposed row. -/
theorem liftUnmarkedQuotient_tensor (R : ResiduePalette D.originalPresentation)
    (left : R.leftOrder ∣ D.period) (right : R.rightOrder ∣ D.period)
    (G : ResidueBoundaryGadget D.unmarkedQuotientPalette word)
    (leftRep : Fin c → Fin l) (rightRep : Fin d → Fin r)
    (leftRead : Function.RightInverse leftRep D.leftClass)
    (rightRead : Function.RightInverse rightRep D.rightClass)
    (leftCount rightCount : ℕ)
    (leftSizes : ∀ x, Nat.card {a // D.leftClass a = x} = leftCount)
    (rightSizes : ∀ y, Nat.card {b // D.rightClass b = y} = rightCount)
    (colour : Fin n → Fin c ⊕ Fin d) :
    (D.liftUnmarkedQuotient R left right G).tensor (Sum.map leftRep rightRep ∘ colour) =
      D.boundaryPhaseGauge (D.fullBoundaryResidues (D.bareLiftUnmarkedQuotient G))
        (Sum.map leftRep rightRep ∘ colour) *
        (D.quotientTwinScalar G leftCount rightCount * (show F.K from G.tensor colour)) := by
  let H := D.liftUnmarkedQuotient R left right G
  let bare := D.bareLiftUnmarkedQuotient G
  let physical := Sum.map leftRep rightRep ∘ colour
  have sort (i : Fin n) : shoreSide (physical i) = shoreSide (colour i) := by
    change shoreSide (Sum.map leftRep rightRep (colour i)) = _
    cases colour i <;> rfl
  by_cases correct : ∀ i, shoreSide (colour i) = word i
  · have physicalCorrect (i : Fin n) : shoreSide (physical i) = word i := (sort i).trans (correct i)
    have matching (i : Fin n) : shoreSide (colour i) = shoreSide (G.ports i) :=
      (correct i).trans (G.typed i).symm
    rw [H.tensor_eq_boundaryPins physical physicalCorrect]
    change (noFieldsInput D.originalPresentation G.input.graph).pinnedValue
      (boundaryLeftPin G.ports physical) (boundaryRightPin G.ports physical) = _
    rw [D.noFieldsInput_pinnedValue_eq_classMoments]
    have phase := D.product_pinnedPhase_eq_boundaryPhaseGauge bare physical physicalCorrect
    change ((∏ v, pinnedPhase D.leftPhase (G.input.graph.val.leftDegree v)
      (boundaryLeftPin G.ports physical v)) * ∏ v, pinnedPhase D.rightPhase (G.input.graph.val.rightDegree v)
      (boundaryRightPin G.ports physical v)) = _ at phase
    rw [phase]
    congr 1
    let pinLeft := boundaryLeftPin G.ports colour
    let pinRight := boundaryRightPin G.ports colour
    let scaleLeft (v : Fin G.input.graph.val.leftVertices) : F.K :=
      if Sum.inl v ∈ Set.range G.ports then 1 else (leftCount : F.K)
    let scaleRight (v : Fin G.input.graph.val.rightVertices) : F.K :=
      if Sum.inr v ∈ Set.range G.ports then 1 else (rightCount : F.K)
    have leftWeight (v : Fin G.input.graph.val.leftVertices) (x : Fin c) :
        pinnedClassWeight D.leftClass D.leftPhase (G.input.graph.val.leftDegree v)
          (boundaryLeftPin G.ports physical v) x = scaleLeft v * pinIndicator (pinLeft v) x := by
      rw [show boundaryLeftPin G.ports physical v = (pinLeft v).map leftRep from boundaryLeftPin_mapClass _ _ _ _ _]
      have isFree := boundaryLeftPin_eq_none_iff G.ports colour matching v
      change pinLeft v = none ↔ _ at isFree
      cases pin : pinLeft v with
      | none =>
        have interior := isFree.mp pin
        simp only [Option.map_none, pinIndicator, mul_one, scaleLeft, ite_eq_right interior]
        exact classMoment_eq_uniform_count D.leftClass D.leftPhase D.period _ leftCount
          D.leftPhase_pow (D.quotient_leftDegree_dvd G v interior) x (leftSizes x)
      | some a =>
        have terminal : Sum.inl v ∈ Set.range G.ports := by
          by_contra interior
          exact Option.some_ne_none _ (pin.symm.trans (isFree.mpr interior))
        simp only [Option.map_some, pinnedClassWeight, leftRead a, scaleLeft, ite_eq_left terminal, one_mul]
    have rightWeight (v : Fin G.input.graph.val.rightVertices) (y : Fin d) :
        pinnedClassWeight D.rightClass D.rightPhase (G.input.graph.val.rightDegree v)
          (boundaryRightPin G.ports physical v) y = scaleRight v * pinIndicator (pinRight v) y := by
      rw [show boundaryRightPin G.ports physical v = (pinRight v).map rightRep from boundaryRightPin_mapClass _ _ _ _ _]
      have isFree := boundaryRightPin_eq_none_iff G.ports colour matching v
      change pinRight v = none ↔ _ at isFree
      cases pin : pinRight v with
      | none =>
        have interior := isFree.mp pin
        simp only [Option.map_none, pinIndicator, mul_one, scaleRight, ite_eq_right interior]
        exact classMoment_eq_uniform_count D.rightClass D.rightPhase D.period _ rightCount
          D.rightPhase_pow (D.quotient_rightDegree_dvd G v interior) y (rightSizes y)
      | some b =>
        have terminal : Sum.inr v ∈ Set.range G.ports := by
          by_contra interior
          exact Option.some_ne_none _ (pin.symm.trans (isFree.mpr interior))
        simp only [Option.map_some, pinnedClassWeight, rightRead b, scaleRight, ite_eq_left terminal, one_mul]
    let g := G.input.graph.val
    let valid := Classical.choose G.input.graph.property
    refine (congrArg₂ (g.weightedBaseValue valid D.core)
      (funext fun v => funext (leftWeight v)) (funext fun v => funext (rightWeight v))).trans ?_
    refine (D.weightedBaseValue_scale_pinWeights g valid pinLeft pinRight scaleLeft scaleRight).trans ?_
    have small := (G.tensor_eq_boundaryPins colour correct).trans
      (G.input.pinnedValue_eq_weightedBaseValue_pinIndicator pinLeft pinRight)
    simp only [unmarked_leftMarks_nil F D.core, unmarked_rightMarks_nil F D.core,
      List.map_nil, List.prod_nil, one_mul] at small
    exact congrArg (D.quotientTwinScalar G leftCount rightCount * ·) small.symm
  · have physicalWrong : ¬ ∀ i, shoreSide (physical i) = word i :=
      fun good => correct (fun i => (sort i).symm.trans (good i))
    change H.tensor physical = _
    rw [ResidueBoundaryGadget.tensor, ite_eq_right physicalWrong,
      ResidueBoundaryGadget.tensor, ite_eq_right correct]
    simp only [mul_zero]

end TwinPhaseCompletionData

end SymPlGH.TwoSorted
