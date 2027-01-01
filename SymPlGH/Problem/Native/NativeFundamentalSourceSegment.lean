module

public import SymPlGH.Problem.Native.NativePoweredSourcePath
public import SymPlGH.Problem.NativeRight.NativeRightCarrySource

/-!
# The original negative right square segment

At the fundamental grade the carry projector is the original
square return. The checked carry theorem supplies both marked
passages and the cube on that same chart, for every allowed
ordered pair of original unit sources.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open SymPlGH.CopyPartition SymPlGH.Envelope SymPlGH.TwoSorted.FieldReaderCycle SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Matrix Classical

variable {q period phasePeriod : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (D : FramedProductData P R)

local notation "pal" => D.residuePalette
local notation "read" => D.presentation.field.complexEmbedding
local notation "leftSite" => (fun _ : Fin 1 => false)
local notation "rightSite" => (fun _ : Fin 1 => true)
local notation "two" => Fin.append rightSite rightSite
local notation "leftColour" => (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q)
local notation "d" => (-(2 : D.residuePalette.PortCurrent))
local notation "p[" x "]" => (fun _ : Fin 1 => x)

variable (rightControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette true
    (rightCarryColour q q) D.presentation.field.complexEmbedding)

local notation "conj" => rightControl.conjugate
local notation "rows" => rightPowerConjugateRows (P := D.presentation) conj 2
local notation "Fine" => FieldReaderClass rows

/-- The occupied cut of the fundamental carry uses the original
negative square return and the fine-chart coordinate length. -/
def fundamentalRightPacketCut (positive : 0 < q) (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj rows q) [Fintype Fine] :
    NativePacketCut pal read rightSite p[d] Fine := by
  let T := D.rightCarryChartForControl (half := 1) rightControl positive hadamard fine fine
  let H := physicalPinChart (singleHostNumbering (rightCarryColour q q))
  refine ⟨H * T.carryChart, NativeCarryChart.physicalChart_isometry (colour := rightCarryColour q q) T.carryChart
      T.carryChart_isometry,
    Units.mk0 (Real.sqrt (fine.width : ℝ) : ℂ) ?_, T.coarseProj,
    Units.mk0 T.coarseScale T.coarseLive, ?_⟩
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast fine.width_pos)).ne'
  · change T.coarseProj.table.map read = read T.coarseScale • ((H * T.carryChart) * (H * T.carryChart)ᴴ)
    have same : T.parent ∘ T.fine = T.fine := funext (rightCarryParent_fineOf (half := 1) fine)
    have charts : T.coarseChart = T.carryChart := by
      change phasedClassChart (T.parent ∘ T.fine) fine.width (read ∘ fieldReaderPhase conj rows q) =
        phasedClassChart T.fine fine.width (read ∘ fun x => fieldReaderPhase conj rows q x ^ 1)
      simp [same]
    simpa only [charts] using T.coarseRead

/-- Package the actual right fundamental carry with the original
unit crossings and projector, at its true negative current. -/
theorem exists_fundamentalRightSourcePacket
    (leftControl : CheckerboardEncoderControl (P := D.presentation) D.residuePalette false leftColour
      D.presentation.field.complexEmbedding)
    (a b : NativeSourceUnit period phasePeriod) (source : a.val.val ≡ 2 + b.val.val [MOD period])
    (positive : 0 < q) (phasePositive : 0 < phasePeriod)
    (leftDivides : (pal).leftOrder ∣ period) (rightDivides : (pal).rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (hadamard : D.presentation.complexMatrix.IsHadamard)
    (fine : FieldReaderClassChart conj rows q) [Fintype Fine]
    (finiteL : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => false)).Finite)
    (finiteR : (ResidueBoundaryGadget.rays pal (fun _ : Fin 2 => true)).Finite)
    (finiteTwo : (ResidueBoundaryGadget.rays pal (operatorContour two two)).Finite)
    (finitePower : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite two) (fiveRailWord rightSite leftSite two))).Finite)
    (finiteFine : (ResidueBoundaryGadget.rays pal (operatorContour
      (fiveRailWord rightSite leftSite rightSite) (fiveRailWord rightSite leftSite rightSite))).Finite) :
    let units := placedNativeSourceUnit leftControl positive phasePositive leftDivides rightDivides torsion
      phaseTorsion hadamard
    ∃ A : NativeMarkedSourcePacket units a b rightSite p[d] Fine,
      A.cut = D.fundamentalRightPacketCut rightControl positive hadamard fine := by
  intro units
  obtain ⟨G,F,s,g,sLive,gLive,leftRead,rightRead,leftBlocks,rightBlocks,_,_,_,_,cube,_⟩ :=
    D.exists_nativeRightCarryCubeWithReader (half := 1) rightControl leftControl a.val b.val a.val b.val
      source source positive phasePositive a.property b.property a.property b.property leftDivides rightDivides
      torsion phaseTorsion hadamard fine fine finiteL finiteR finiteTwo finitePower finiteFine
  let J := D.fundamentalRightPacketCut rightControl positive hadamard fine
  let l : NativePacketPassage J false leftColour := ⟨_,leftBlocks,G,Units.mk0 s sLive,leftRead⟩
  let r : NativePacketPassage J true (rightCarryColour q q) :=
    ⟨_,rightBlocks,F,Units.mk0 g gLive,rightRead⟩
  exact ⟨⟨J,l,r,cube⟩,rfl⟩

end SymPlGH.TwoSorted.FramedProductData
