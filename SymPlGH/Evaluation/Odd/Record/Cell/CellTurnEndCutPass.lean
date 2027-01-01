module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndOnWireRaw
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPassAt
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The sandwich of the scaled turned centre is the right action of the transported end cut (Section 15)

Section 15 (the closure of the passed centre), Lemma 15.17 (the end cut).

The closure of `centreKappa Y • centreTurn Y e` against the full right leg on the wire twin and its adjoint is the
right action of `cellEndCutPass`, transported through the realization of the probes (`turn_cellEndCutPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 650000
set_option maxRecDepth 8000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY Notation.BraidedY Notation.ιP Notation.H_pV_etc Notation.UReal
  Notation.inclTF Notation.MP Notation.ScaleS Notation.endW Notation.evW_lamW_etc


set_option hygiene false in
local notation "upW" => (InducedCategory.homMk (cellJHost Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos).unit : 𝟙_ _ ⟶
      Y.probeWord)

/-- The end map on the wire, unfolded. -/
theorem endW_unfold :
    rawEnd (MP) ((cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ)) •
      (Y.cellJCupL ≫ (((evW) ≫ (lamW)) ⊗ₘ (evW)))) (vacPassW) = (endW) := by
  have hc : Y.cellJCupL = (upW) ≫ (AWY).adjoint (MP) := rfl
  have hw := (congrArg (· ≫ (((evW) ≫ (lamW)) ⊗ₘ (evW))) hc).trans
    (Category.assoc (upW) ((AWY).adjoint (MP)) (((evW) ≫ (lamW)) ⊗ₘ (evW)))
  exact congrArg (fun w => rawEnd (MP) ((cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ)) • w) (vacPassW)) hw

/-- The end map on the wire is the end cut compressed by the inclusion and the real probe map. -/
theorem endOnWire_eq (c : FineCut Y.d.conjMirror) :
    endOnWire Y (centreKappa Y) = (TW) ≫ (endW) ≫ Y.probeRealW := by
  have h : (cutW) = (endW) :=
    (congrArg (rawEnd (MP) ((cellJk Y.M Y.d ^ 2 * ((Y.hostDB : ℝ) : ℂ)) •
      (Y.cellJCupL ≫ (((evW) ≫ (lamW)) ⊗ₘ (evW))))) Y.end_vacPass).trans Y.endW_unfold
  exact (Y.endOnWire_raw c).trans (congrArg (fun d => (TW) ≫ d ≫ Y.probeRealW) h)

/-- The sandwich of the scaled turned centre is the right action of the transported end cut. -/
theorem turn_cellEndCutPass :
    ((AWY).adjoint (centreKappa Y • centreTurn Y (eZ)) ▷ (H)) ≫
      (α_ (BraidedY).hostDetector.obj (cellWv Y) (H)).hom ≫
      ((BraidedY).hostDetector.obj ◁ cellLegR Y Y.jHostChartW) ≫ (centreKappa Y • centreTurn Y (eZ)) =
      (cellWv Y ◁ ((TW) ≫ (endW) ≫ Y.probeRealW)) ≫ cellLegR Y Y.jHostChartW :=
  (Y.turn_endOnWire (centreKappa Y)).trans
    (congrArg (fun d => (cellWv Y ◁ d) ≫ cellLegR Y Y.jHostChartW) (Y.endOnWire_eq Y.jFineCut))

end RNatCell
end SymPlGH.Evaluation.Odd.Record
