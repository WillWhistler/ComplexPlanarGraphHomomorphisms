module

public import SymPlGH.Problem.Native.NativeGradedRightSourceSegment

/-!
# The original marked right packet with both of its passages read

The packet of `exists_gradedRightSourcePacket_withLeftRead`, with its right passage read as well:
the fused passage of the coarse right power passage of its source path and the reverse-end diagonal
of the fine passage of the base path (Section 14 and Lemma 14.13).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle
open scoped Matrix

variable {q period phasePeriod half : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "charge" => (fun _ : Fin 1 => -((2*half : ℕ) : D.residuePalette.PortCurrent))

variable (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "fineRows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "coarseRows" => rightPowerConjugateRows (P := D.presentation) conj (2*half)
local notation "Fine" => FieldReaderClass fineRows
local notation "Coarse" => FieldReaderClass coarseRows

/-- The two original marked higher-grade passages make one genuine packet on the occupied fused cut,
with the left passage the restricted charged cycle of its source path and the right passage the fused
passage of the coarse right power passage of that path and the reverse-end diagonal of the fine
passage of the base path (Section 14 and Lemma 14.13). -/
theorem exists_gradedRightSourcePacket_withReads
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false leftColour
      D.presentation.field.complexEmbedding)
    (a b a₀ b₀ : NativeSourceUnit period phasePeriod)
    (source : a.val.val ≡ (2*half) + b.val.val [MOD period])
    (fundamental : a₀.val.val ≡ 2 + b₀.val.val [MOD period])
    (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj fineRows q) (coarse : FieldReaderClassChart conj coarseRows q)
    [Fintype Fine] [Fintype Coarse]
    (finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite) :
    let units := placedNativeSourceUnit leftControl positive phasePositive leftDivides rightDivides torsion
      phaseTorsion hadamard
    let T := D.rightCarryChartForControl (half := half) rightControl positive hadamard fine coarse
    ∃ A : NativeMarkedSourcePacket units a b rightSite charge Fine,
      A.cut = D.gradedRightPacketCut rightControl positive hadamard fine coarse ∧
      A.left.operator = restrictProbePassage T.carryChart
        ((q : ℂ)⁻¹ • leftChargedCycleMatrix read a.val b.val) ∧
      (∀ i, A.right.operator *ᵥ Pi.single (i,T.fine i) 1 = Pi.single (T.fine i,i) 1) ∧
      A.right.operator = rightCarryPassage T.parent (read ∘ T.transition)
        (successiveCarrierPassage (rightPowerRightMatrix read conj coarse a.val b.val)
          (reverseEndCoarsePassage (rightPowerRightMatrix read conj fine a₀.val b₀.val))) := by
  intro units T
  obtain ⟨G,F,s,g,sLive,gLive,leftRead,rightRead,leftBlocks,rightBlocks,leftRestriction,rightPoint,_,_,cube,_⟩ :=
    D.exists_nativeRightCarryCubeWithReader (half := half) rightControl leftControl
      a.val b.val a₀.val b₀.val source fundamental positive phasePositive
      a.property b.property a₀.property b₀.property leftDivides rightDivides
      torsion phaseTorsion hadamard fine coarse finiteL finiteR finiteTwo finitePower finiteFine
  let J := D.gradedRightPacketCut rightControl positive hadamard fine coarse
  let l : NativePacketPassage J false leftColour := ⟨_,leftBlocks,G,Units.mk0 s sLive,leftRead⟩
  let r : NativePacketPassage J true (rightCarryColour q q) := ⟨_,rightBlocks,F,Units.mk0 g gLive,rightRead⟩
  exact ⟨⟨J,l,r,cube⟩,rfl,leftRestriction,rightPoint,rfl⟩

end SymPlGH.TwoSorted.FramedProductData
