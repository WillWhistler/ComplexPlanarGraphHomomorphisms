module

public import SymPlGH.Problem.NativeRight.NativeRightCarryClassReader
public import SymPlGH.Problem.NativeRight.NativeRightClassProjection

/-!
# The one-site neutral class reader on an original right carry
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers

open SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.Envelope SymPlGH.CopyPartition SymPlGH.TwoSorted.MarkedRectangularOperator Matrix
open scoped Classical Matrix Kronecker

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  {D : FramedProductData P R} [Nonempty (Fin q)]
  {rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding}
  (C : D.RightEntranceCarriers rightControl period phasePeriod)
  (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)
  (tag : RightCarryLabel period phasePeriod)

local notation "K" => D.presentation.field.K
local notation "embed" => D.presentation.field.complexEmbedding
local notation "site" => (fun _ : Fin 1 => true)
local notation "H" => physicalPinChart (singleHostNumbering (rightCarryColour q q))
local notation "rows" => rightPowerConjugateRows (P := D.presentation) rightControl.conjugate 2
local notation "Fine" => FieldReaderClass (rows)
local notation "T" => D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard
  C.fine (C.coarse tag.power)
local notation "letter" => (C.packetAt leftControl tag).val
local notation "atSource" => (C.packetAt leftControl (neutralLabelAt tag)).val.cut

/-- Use the actual cut of the neutral label at this carry's
original incoming source. Retyping its zero current leaves the
paid projector on the same one-site coordinate. -/
def originalNeutralCarryReader : NativePacketCut D.residuePalette embed site 0 (Fine) :=
  NativePacketCut.retypeCurrents (atSource) (C.original_neutralLabelAt_current leftControl tag)

omit [Nonempty (Fin q)] in
/-- The chart of the neutral carry reader is `H` times the neutral chart. -/
theorem originalNeutralCarryReader_chart :
    (C.originalNeutralCarryReader leftControl tag).chart = H * (T).neutralChart := by
  rw [originalNeutralCarryReader, NativePacketCut.retypeCurrents_chart,
    (C.packetAt leftControl (neutralLabelAt tag)).property, C.cut_chart]
  change H * phasedClassChart (fieldReaderClass (rows)) C.fine.width
    (fun x => (embed (fieldReaderPhase rightControl.conjugate (rows) q x)) ^ (0 : ℕ)) = _
  simp only [pow_zero]
  rfl

set_option maxRecDepth 2350 in
/-- The physical right passage on the selected signed letter
restricts to the neutral class reader at its issued source. Its
opposite therefore carries that same occupied chart, and the
restricted forward map retains the precise marked field payment. -/
theorem exists_originalRightNeutralCarryPassage :
    let reader := C.originalNeutralCarryReader leftControl tag
    let E := rightControl.hostPacketCut.chartᴴ * reader.chart
    let forward := rightCarryClassPassage E (letter).right.operator
    let mark := (T).placedClassPassage (letter).right.placed rightControl.mirror
    (letter).right.operatorᴴ * ((1 : Matrix Fine Fine ℂ) ⊗ₖ E) =
      (E ⊗ₖ (1 : Matrix Fine Fine ℂ)) * forwardᴴ ∧
    CheckerboardBlockProjections forward ∧
    (∀ j : Fine, forward *ᵥ Pi.single (j,j) 1 = Pi.single (j,j) 1) ∧
    ∃ paid : (reader.tensor (letter).cut).PaidMap ((letter).cut.tensor reader) forward,
      paid.placed = mark ∧
      (paid.scale : K) = (T).classPassageScale rightControl.conjugate ((letter).right.scale : K) := by
  intro reader E forward mark
  let A := (letter).right.operator
  let G := (letter).right.placed
  let s := (letter).right.scale
  let V := (T).neutralChart
  have cutRead : (letter).cut.chart = H * (T).carryChart := by
    rw [(C.packetAt leftControl tag).property]
    rfl
  have rawRead : G.table.map embed = embed (s : K) •
      (orderedProductChart (H * (T).carryChart) H * A *
        (orderedProductChart H (H * (T).carryChart))ᴴ) := by
    have read := (letter).right.read
    rw [cutRead] at read
    exact read
  have finite : (ResidueBoundaryGadget.rays D.residuePalette (operatorContour site site)).Finite := by
    rw [show operatorContour site site = (fun _ : Fin 2 => true) from by funext i; fin_cases i <;> rfl]
    exact C.finiteR
  obtain ⟨slide, blocks, matched, physical⟩ := (T).rightClassReader_laws_of_frt A (letter).right.blocks
    (C.packetAt_rightPoint leftControl tag) G (s : K) s.ne_zero rawRead rightControl.mirror rightControl.conjugate
    rightControl.compatible rightControl.edge rightControl.left rightControl.right rightControl.complete finite
  have read : reader.chart = H * V := C.originalNeutralCarryReader_chart leftControl tag
  have coordinates : E = V := by
    change Hᴴ * reader.chart = V
    rw [read, ← Matrix.mul_assoc, physicalPinChart_isometry, Matrix.one_mul]
  have action : forward = rightCarryClassPassage V A := by
    change rightCarryClassPassage E A = _
    rw [coordinates]
  refine ⟨?_, action.symm ▸ blocks, fun j => action.symm ▸ matched j, ?_⟩
  · rw [coordinates, action]
    let I : Matrix Fine Fine ℂ := 1
    have returnSlide : Aᴴ * (I ⊗ₖ (V * Vᴴ)) = ((V * Vᴴ) ⊗ₖ I) * Aᴴ := by
      have forwardSlide : A * ((V * Vᴴ) ⊗ₖ I) = (I ⊗ₖ (V * Vᴴ)) * A := slide
      have other := congrArg Matrix.conjTranspose forwardSlide
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose, I] using other.symm
    have compressed : restrictProbePassage V Aᴴ = (rightCarryClassPassage V A)ᴴ := by
      rw [restrictProbePassage_eq_compression, rightCarryClassPassage]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← compressed]
    exact restrictProbePassage_slide V Aᴴ (restrictProbePassage_block_slide_of_projection Aᴴ V
      (T).neutralChart_isometry returnSlide)
  · let pay := Units.mk0 ((T).classPassageScale rightControl.conjugate (s : K))
      ((T).classPassageScale_ne_zero rightControl.conjugate s.ne_zero)
    refine ⟨⟨mark,pay,?_⟩,rfl,rfl⟩
    have price : (reader.tensor (letter).cut).multiplier ((letter).cut.tensor reader) pay = embed (pay : K) := by
      change embed (pay : K) * (↑(((letter).cut.gauge * reader.gauge) /
        (reader.gauge * (letter).cut.gauge) : ℂˣ) : ℂ) = _
      rw [mul_comm (letter).cut.gauge reader.gauge, div_self', Units.val_one, mul_one]
    rw [price]
    change mark.table.map embed = embed (pay : K) •
      (orderedProductChart (letter).cut.chart reader.chart * forward *
        (orderedProductChart reader.chart (letter).cut.chart)ᴴ)
    rw [cutRead, read, action]
    exact physical

end SymPlGH.TwoSorted.FramedProductData.RightEntranceCarriers
