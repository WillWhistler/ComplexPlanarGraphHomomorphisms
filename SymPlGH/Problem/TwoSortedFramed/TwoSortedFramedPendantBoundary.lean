module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryRays
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantShift

/-!
# Ordered assembly of rooted framed shifts

Only the private vertices receive attachments. The local grade
records the degree added by the copies. The assembly read uses the
literal unary values and original edge kernel on the unchanged
host sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {word : Fin n → Bool} {D : FramedProductData P R}

/-- Marks and copies to place at the private sites of a framed host. -/
structure FramedPendantPlacement (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (H : ResidueBoundaryGadget D.residuePalette word) where
  leftMarks : Fin H.input.graph.val.leftVertices → List (Fin P.leftFields.length)
  rightMarks : Fin H.input.graph.val.rightVertices → List (Fin P.rightFields.length)
  leftCopies : Fin H.input.graph.val.leftVertices → Fin D.leftPeriod
  rightCopies : Fin H.input.graph.val.rightVertices → Fin D.rightPeriod
  leftBare : ∀ v, Sum.inl v ∈ Set.range H.ports → leftMarks v = [] ∧ (leftCopies v).val = 0
  rightBare : ∀ v, Sum.inr v ∈ Set.range H.ports → rightMarks v = [] ∧ (rightCopies v).val = 0
  leftLegal : ∀ v, Sum.inl v ∉ Set.range H.ports →
    (leftMarks v |>.map R.left_grade).sum % R.leftOrder =
      (H.input.graph.val.leftDegree v + (leftCopies v).val *
        TwinPhaseCompletionData.boundaryVertexDegree L.pendant.input.graph.val (L.pendant.ports 0)) % R.leftOrder
  rightLegal : ∀ v, Sum.inr v ∉ Set.range H.ports →
    (rightMarks v |>.map R.right_grade).sum % R.rightOrder =
      (H.input.graph.val.rightDegree v + (rightCopies v).val *
        TwinPhaseCompletionData.boundaryVertexDegree T.pendant.input.graph.val (T.pendant.ports 0)) % R.rightOrder

namespace FramedPendantPlacement

variable {L : LeftFramedPendantShift D} {T : RightFramedPendantShift D}
  {H : ResidueBoundaryGadget D.residuePalette word} (C : FramedPendantPlacement L T H)

/-- The effective weight of a left vertex: the graded product of its marks times the left pendant
    tensor raised to the number of copies at the vertex. -/
def effectiveLeft (v : Fin H.input.graph.val.leftVertices) (x : Fin l) : P.field.K :=
  gradedProductTable P.leftFields (C.leftMarks v) x *
    L.pendant.tensor (fun _ => Sum.inl x) ^ (C.leftCopies v).val

/-- The effective weight of a right vertex: the graded product of its marks times the right pendant
    tensor raised to the number of copies at the vertex. -/
def effectiveRight (v : Fin H.input.graph.val.rightVertices) (y : Fin r) : P.field.K :=
  gradedProductTable P.rightFields (C.rightMarks v) y *
    T.pendant.tensor (fun _ => Sum.inr y) ^ (C.rightCopies v).val

end FramedPendantPlacement

/-- Ordered private attachment with its literal tensor reading.
The old sites embed in the result and preserve the exposed
vertices and their incidence degrees. -/
def OrderedPrivatePendantAssembly (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (word : Fin n → Bool) : Prop :=
  ∀ (H : ResidueBoundaryGadget D.residuePalette word), H.UnmarkedTerminals →
    ∀ (C : FramedPendantPlacement L T H),
      ∃ (G : ResidueBoundaryGadget R word)
        (left : Fin H.input.graph.val.leftVertices ↪ Fin G.input.graph.val.leftVertices)
        (right : Fin H.input.graph.val.rightVertices ↪ Fin G.input.graph.val.rightVertices),
        G.UnmarkedTerminals ∧
        (∀ i, Sum.map left right (H.ports i) = G.ports i) ∧
        (∀ i, TwinPhaseCompletionData.boundaryVertexDegree H.input.graph.val (H.ports i) =
          TwinPhaseCompletionData.boundaryVertexDegree G.input.graph.val (G.ports i)) ∧
        ∀ colour, G.tensor colour = H.weightedRead P.block C.effectiveLeft C.effectiveRight colour

set_option backward.isDefEq.respectTransparency false in
/-- Realizing the private pendant copies gives the original ordered
tensor, up to the terminal gauge and one common nonzero scalar. -/
theorem FramedProductData.exists_originalBoundary_of_pendantShifts
    (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (assembly : OrderedPrivatePendantAssembly L T word)
    (H : ResidueBoundaryGadget D.residuePalette word) (bare : H.UnmarkedTerminals) :
    ∃ G : ResidueBoundaryGadget R word, G.UnmarkedTerminals ∧
      ∃ scalar : P.field.K, scalar ≠ 0 ∧
        (H.tensor : (Fin n → Fin l ⊕ Fin r) → P.field.K) =
          scalar • D.exposedGaugeLinear (D.boundaryGaugePattern H) G.tensor := by
  let g := H.input.graph.val
  choose leftWord leftCount left_grade leftRead using
    (fun v (interior : Sum.inl v ∉ Set.range H.ports) =>
      L.exists_for_framedWord (H.input.leftMarks v) (g.leftDegree v) (H.legal.1 v interior))
  choose rightWord rightCount right_grade rightRead using
    (fun v (interior : Sum.inr v ∉ Set.range H.ports) =>
      T.exists_for_framedWord (H.input.rightMarks v) (g.rightDegree v) (H.legal.2 v interior))
  let C : FramedPendantPlacement L T H := {
    leftMarks := fun v => if h : Sum.inl v ∉ Set.range H.ports then leftWord v h else []
    rightMarks := fun v => if h : Sum.inr v ∉ Set.range H.ports then rightWord v h else []
    leftCopies := fun v => if h : Sum.inl v ∉ Set.range H.ports then leftCount v h else ⟨0,D.leftPeriodPositive⟩
    rightCopies := fun v => if h : Sum.inr v ∉ Set.range H.ports then rightCount v h else ⟨0,D.rightPeriodPositive⟩
    leftBare := fun v terminal => by
      simp only [dite_eq_right (not_not_intro terminal),Fin.val_mk,and_self]
    rightBare := fun v terminal => by
      simp only [dite_eq_right (not_not_intro terminal),Fin.val_mk,and_self]
    leftLegal := fun v interior => by
      simp only [dite_eq_left interior]
      exact left_grade v interior
    rightLegal := fun v interior => by
      simp only [dite_eq_left interior]
      exact right_grade v interior }
  obtain ⟨G,_,_,unmarked,_,_,placed⟩ := assembly H bare C
  let framedL (v : Fin g.leftVertices) : Fin l → P.field.K :=
    gradedProductTable D.presentation.leftFields (H.input.leftMarks v)
  let framedR (v : Fin g.rightVertices) : Fin r → P.field.K :=
    gradedProductTable D.presentation.rightFields (H.input.rightMarks v)
  let originalL (v : Fin g.leftVertices) (x : Fin l) : P.field.K :=
    if Sum.inl v ∈ Set.range H.ports then 1 else framedL v x * D.leftGauge x ^ g.leftDegree v
  let originalR (v : Fin g.rightVertices) (y : Fin r) : P.field.K :=
    if Sum.inr v ∈ Set.range H.ports then 1 else framedR v y * D.rightGauge y ^ g.rightDegree v
  let scaleL (v : Fin g.leftVertices) := L.scalar ^ (C.leftCopies v).val
  let scaleR (v : Fin g.rightVertices) := T.scalar ^ (C.rightCopies v).val
  let scale := (∏ v, scaleL v) * ∏ v, scaleR v
  have nonzero : scale ≠ 0 := mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ L.scalar_ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun v _ => pow_ne_zero _ T.scalar_ne_zero))
  have matchL : C.effectiveLeft = fun v x => scaleL v * originalL v x := by
    funext v x
    by_cases terminal : Sum.inl v ∈ Set.range H.ports
    · obtain ⟨noMarks,noCopies⟩ := C.leftBare v terminal
      have unit : originalL v x = 1 := ite_eq_left terminal
      simp [FramedPendantPlacement.effectiveLeft,scaleL,unit,noMarks,noCopies,gradedProductTable]
    · have marks : C.leftMarks v = leftWord v terminal := dite_eq_left terminal
      have copies : C.leftCopies v = leftCount v terminal := dite_eq_left terminal
      simp only [FramedPendantPlacement.effectiveLeft,scaleL,originalL,ite_eq_right terminal,marks,copies]
      exact leftRead v terminal x
  have matchR : C.effectiveRight = fun v y => scaleR v * originalR v y := by
    funext v y
    by_cases terminal : Sum.inr v ∈ Set.range H.ports
    · obtain ⟨noMarks,noCopies⟩ := C.rightBare v terminal
      have unit : originalR v y = 1 := ite_eq_left terminal
      simp [FramedPendantPlacement.effectiveRight,scaleR,unit,noMarks,noCopies,gradedProductTable]
    · have marks : C.rightMarks v = rightWord v terminal := dite_eq_left terminal
      have copies : C.rightCopies v = rightCount v terminal := dite_eq_left terminal
      simp only [FramedPendantPlacement.effectiveRight,scaleR,originalR,ite_eq_right terminal,marks,copies]
      exact rightRead v terminal y
  refine ⟨G,unmarked,scale⁻¹,inv_ne_zero nonzero,?_⟩
  funext colour
  have framed : (H.tensor colour : P.field.K) =
      D.exposedGauge (D.boundaryGaugePattern H) colour * H.weightedRead P.block originalL originalR colour := by
    rw [H.tensor_eq_weightedRead]
    exact D.weightedRead_gauged_eq_exposedGauge_mul H originalL framedL originalR framedR
      (fun v inside x => ite_eq_right inside) (fun v inside y => ite_eq_right inside)
      (fun v terminal x => ⟨ite_eq_left terminal,by simp [framedL,bare.1 v terminal,gradedProductTable]⟩)
      (fun v terminal y => ⟨ite_eq_left terminal,by simp [framedR,bare.2 v terminal,gradedProductTable]⟩)
      colour
  have exactPlacement : G.tensor colour = scale * H.weightedRead P.block originalL originalR colour := by
    rw [placed colour,matchL,matchR,H.weightedRead_mul_vertexScalars]
  change (H.tensor colour : P.field.K) =
    scale⁻¹ * (D.exposedGauge (D.boundaryGaugePattern H) colour * G.tensor colour)
  rw [framed,exactPlacement]
  calc
    _ = (scale⁻¹ * scale) *
        (D.exposedGauge (D.boundaryGaugePattern H) colour * H.weightedRead P.block originalL originalR colour) := by
      rw [inv_mul_cancel₀ nonzero,one_mul]
    _ = _ := by ring

open SymPlGH.TwoSorted.ResidueBoundaryGadget in
/-- With actual private attachments, finite original product rays
and finite framed rays agree at this ordered boundary. -/
theorem FramedProductData.finite_unmarkedFramedRays_iff_of_pendantShifts
    (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (assembly : OrderedPrivatePendantAssembly L T word) :
    (unmarkedRays D.residuePalette word).Finite ↔ (unmarkedRays R word).Finite := by
  refine ⟨D.finite_unmarkedOriginalRays_of_finite_framedRays,fun finite => ?_⟩
  apply D.finite_unmarkedFramedRays_of_realization finite
  intro H bare
  obtain ⟨G,unmarked,scalar,_,read⟩ := D.exists_originalBoundary_of_pendantShifts L T assembly H bare
  exact ⟨G,unmarked,scalar,read⟩

open SymPlGH.TwoSorted.ResidueBoundaryGadget in
/-- Exact entry periods carry the same comparison to each charge
of the unmarked local language. -/
theorem FramedProductData.finite_localUnmarkedRays_iff_of_pendantShifts
    (L : LeftFramedPendantShift D) (T : RightFramedPendantShift D)
    (assembly : OrderedPrivatePendantAssembly L T word)
    (period : ℕ) (periodic : ∀ x y, D.presentation.block x y ^ period = 1) :
    (∀ charge : ChargeWord (D.residuePalette.phaseLoosened period) word,
      (unmarkedRaysAt (D.residuePalette.phaseLoosened period) word charge).Finite) ↔
    (unmarkedRays R word).Finite := by
  rw [← unmarkedRays_finite_iff_all_charges,
    phaseLoosened_unmarkedRays_eq D.residuePalette period word periodic]
  exact D.finite_unmarkedFramedRays_iff_of_pendantShifts L T assembly

end SymPlGH.TwoSorted
