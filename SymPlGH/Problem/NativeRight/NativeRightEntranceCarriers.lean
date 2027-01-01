module

public import SymPlGH.Problem.NativeRight.NativeRightEntranceResidues
public import SymPlGH.Problem.Native.NativeGradedRightSourceReads
public import SymPlGH.Problem.NativeSource.NativeSourceOneSegmentRoster

/-!
# The fixed original right carrier catalogue

The selected packets have their actual marked projection and
both source passages at each finite label. Each occurrence's
incidence slot reads that same original carrier and source path.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "charge[" k "]" => (fun _ : Fin 1 => -((2*k : ℕ) : D.residuePalette.PortCurrent))

variable (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
    D.presentation.field.complexEmbedding)
  (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "coarseRows[" k "]" => rightPowerConjugateRows (P := D.presentation) conj (2*k)
local notation "Fine" => FieldReaderClass fineRows
local notation "Label" => RightCarryLabel period phasePeriod

/-- Fixed two-power carry data on both physical shores, with a
coarse class chart at each finite grade of the original palette. -/
structure RightEntranceCarriers (period phasePeriod : ℕ) where
  large : 1 < period
  positive : 0 < q
  phasePositive : 0 < phasePeriod
  leftDivides : (pal).leftOrder ∣ period
  rightDivides : (pal).rightOrder ∣ period
  torsion : ∀ i j, D.presentation.block i j ^ period = 1
  phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1
  hadamard : D.presentation.complexMatrix.IsHadamard
  baseStart : NativeSourceUnit period phasePeriod
  baseFinish : NativeSourceUnit period phasePeriod
  basePath : baseStart.val.val ≡ 2 + baseFinish.val.val [MOD period]
  fine : FieldReaderClassChart conj fineRows q
  coarse : (k : Fin period) → FieldReaderClassChart conj coarseRows[k.val] q
  finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite
  finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite
  finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite
  finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
    (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite
  finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
    (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite

namespace RightEntranceCarriers

variable {D rightControl} (C : D.RightEntranceCarriers rightControl period phasePeriod)

/-- The same named native source crossing at both occurrences. -/
def source := placedNativeSourceUnit leftControl C.positive C.phasePositive C.leftDivides C.rightDivides
  C.torsion C.phaseTorsion C.hadamard

/-- The actual marked projector of the selected power on the
fixed original fine class numbering. -/
def cut (k : Fin period) :
    NativePacketCut D.residuePalette read rightSite charge[k.val] Fine :=
  D.gradedRightPacketCut (half := k.val) rightControl C.positive C.hadamard C.fine (C.coarse k)


abbrev chosenCarryChart (tag : Label) :=
  (D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
    (C.coarse tag.power)).carryChart

def selectedPacket (tag : Label) :
    {A : NativeMarkedSourcePacket (C.source leftControl) tag.start tag.finish rightSite charge[tag.power.val] Fine //
      A.cut = C.cut tag.power ∧
      A.left.operator = restrictProbePassage (C.chosenCarryChart tag)
        ((q : ℂ)⁻¹ • leftChargedCycleMatrix read tag.start.val tag.finish.val) ∧
      (∀ i, A.right.operator *ᵥ Pi.single (i,(D.rightCarryChartForControl (half := tag.power.val) rightControl
        C.positive C.hadamard C.fine (C.coarse tag.power)).fine i) 1 =
        Pi.single ((D.rightCarryChartForControl (half := tag.power.val) rightControl
          C.positive C.hadamard C.fine (C.coarse tag.power)).fine i,i) 1) ∧
      A.right.operator = rightCarryPassage (D.rightCarryChartForControl (half := tag.power.val) rightControl
          C.positive C.hadamard C.fine (C.coarse tag.power)).parent
        (read ∘ (D.rightCarryChartForControl (half := tag.power.val) rightControl
          C.positive C.hadamard C.fine (C.coarse tag.power)).transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj (C.coarse tag.power) tag.start.val tag.finish.val)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj C.fine C.baseStart.val C.baseFinish.val)))} := by
  let found := D.exists_gradedRightSourcePacket_withReads (half := tag.power.val) rightControl leftControl
    tag.start tag.finish C.baseStart C.baseFinish tag.property C.basePath C.positive C.phasePositive
    C.leftDivides C.rightDivides C.torsion C.phaseTorsion C.hadamard C.fine (C.coarse tag.power)
    C.finiteL C.finiteR C.finiteTwo C.finitePower C.finiteFine
  exact ⟨Classical.choose found,Classical.choose_spec found⟩

/-- The actual two source passages on the selected projection. -/
def packetAt (tag : Label) :
    {A : NativeMarkedSourcePacket (C.source leftControl) tag.start tag.finish rightSite charge[tag.power.val] Fine //
      A.cut = C.cut tag.power} :=
  ⟨(C.selectedPacket leftControl tag).val,(C.selectedPacket leftControl tag).property.1⟩

/-- The same selected old packet has its original left passage
at exactly its named first and last source units. -/
theorem packetAt_leftRead (tag : Label) :
    let J := (D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
      (C.coarse tag.power)).carryChart
    (C.packetAt leftControl tag).val.left.operator = restrictProbePassage J
      ((q : ℂ)⁻¹ • leftChargedCycleMatrix read tag.start.val tag.finish.val) :=
  (C.selectedPacket leftControl tag).property.2.1

/-- The own passage fixes the original selected fine-class
coordinate, at the same physical right numeral. -/
theorem packetAt_rightPoint (tag : Label) :
    let T := D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine (C.coarse
        tag.power)
    ∀ i, (C.packetAt leftControl tag).val.right.operator *ᵥ Pi.single (i,T.fine i) 1 =
      Pi.single (T.fine i,i) 1 :=
  (C.selectedPacket leftControl tag).property.2.2.1

/-- The own passage of the selected packet is the fused passage of the coarse right power
passage of its named source path and the reverse-end diagonal of the fine passage of the base
path (Section 14 and Lemma 14.13). -/
theorem packetAt_rightRead (tag : Label) :
    let T := D.rightCarryChartForControl (half := tag.power.val) rightControl C.positive C.hadamard C.fine
      (C.coarse tag.power)
    (C.packetAt leftControl tag).val.right.operator =
      rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj (C.coarse tag.power) tag.start.val tag.finish.val)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj C.fine C.baseStart.val C.baseFinish.val))) :=
  (C.selectedPacket leftControl tag).property.2.2.2

/-- Retain the original directed one-site cut chosen by this
finite label when making the source-one segment roster. -/
def original (tag : Label) : NativeOriginalSegment (C.source leftControl) :=
  ⟨tag.start,tag.finish,1,rightSite,charge[tag.power.val],Fine,(C.packetAt leftControl tag).val⟩

end RightEntranceCarriers
end SymPlGH.TwoSorted.FramedProductData
