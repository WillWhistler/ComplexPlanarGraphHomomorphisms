module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCableLeg
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegLWUnitor
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsTwistPins
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitPinK3
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# CellHostCableEntry

The entry of the single-wire host cable at the reference pin (Lemma 15.17): the host cable of the single dual letter
followed by the side action, read at the reference pin, is the scaled reading of the left leg of the host chart
(`single_host_cable_entry`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY

set_option maxHeartbeats 4500000 in
/-- An entry of the cable of the host through a single letter. -/
theorem single_host_cable_entry (hcup : cupWire Y ∈ (EActY).actual)
    (a : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) (x y : Fin q × Unit) :
    pairReadAll Y (hostCable Y (hostLetterPassesWhole Y) [false] ≫ cellSideLU Y)
        (cellPairPt S, (cellWEquiv Y).symm x)
        (cellPairPt S, (cellAppendEquiv Y (HostY).obj (wireListWord Y [false])).symm
          (a, (cellWEquiv Y).symm y)) =
      (cSY) * cellMidL Y (cellLegL Y (hostChartU Y)) a x y := by
  have ha := Y.single_host_cable_leg hcup
  have hact : (hostCable Y (hostLetterPassesWhole Y) [false] ≫ cellSideLU Y).hom ∈ (EActY).actual :=
    (EActY).comp_mem (hostCable_actual Y (wholeHostCode Y) (hostLetterPassesWhole Y) [false])
      (cellSideLU_actual Y hcup)
  have hcg : ((cSY) • Y.cellLegLW (hostChartU Y)).hom ∈ (EActY).actual := ha ▸ hact
  have e := congrArg (fun M => M (cellPairPt S, (cellWEquiv Y).symm x)
      (cellPairPt S, (cellAppendEquiv Y (HostY).obj (wireListWord Y [false])).symm
        (a, (cellWEquiv Y).symm y))) (congrArg (pairReadAll Y) ha)
  have h := pairReadAll_cellLegLW Y (hostChartU_actual Y)
  kernel_exact e.trans ((pairReadAll_smul Y (cellLegLW_actual Y (hostChartU_actual Y)) hcg
    (cellPairPt S, (cellWEquiv Y).symm x) (cellPairPt S, (cellAppendEquiv Y (HostY).obj
      (wireListWord Y [false])).symm (a, (cellWEquiv Y).symm y))).trans
      (congrArg ((cSY) * ·) (congrFun (congrFun h (cellPairPt S, (cellWEquiv Y).symm x))
        (cellPairPt S, (cellAppendEquiv Y (HostY).obj (cellW Y)).symm (a, (cellWEquiv Y).symm y)))))
end RNatCell
end SymPlGH.Evaluation.Odd.Record
