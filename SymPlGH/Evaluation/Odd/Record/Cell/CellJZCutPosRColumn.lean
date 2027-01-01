module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMapR
public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitFirstLeg
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeReadUnitFirst
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# CellJZCutPosRColumn

The second position map on the scaled legs (Lemma 15.17, reading the diagonal at the common reference): the end cut
of the comparison code is erased, so the second position map is the host unit on the first leg beside the included
centre (`jzCutPosR_unitFirst`); its column at the copied pair is the unit column times the compressed column of the
included centre (`jzCutPosR_column`); and Σ_y F(y, k) Σ_w E_J(w, y) (s P(w)) = 1 ⊗ ((c_S s) L_k) with L_k the middle
action of the host chart leg against that column (`jzCutPosR_column_legs_cut`).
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

set_option maxHeartbeats 2000000 in
/-- The second position map with the unit in the first factor. -/
theorem jzCutPosR_unitFirst (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    Y.jzCutPosR Dm n h = (λ_ (HostY).obj).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ ((zWordCode Y).eOf ≫ (ιP))) := by
  refine InducedCategory.hom_ext ?_
  kernel_exact unitFirst_cut (zWordCode Y).eOf.hom ((VacY true).ι ⊗ₘ (VacY false).ι) etaY
    (Y.jCutCode Dm n h).e.hom ((EvY) ≫ (LamY)) (Y.jCutCode_secondUnitLeg Dm n h hr hm) Y.zCentre_incl_fix

set_option maxHeartbeats 2000000 in
/-- The column of the second position map. -/
theorem jzCutPosR_column (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hread : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (k : (zWordCode Y).codeR.H)
    (a b : Fine.wordTy (YB) ((CBaseY) (XW))) :
    ∑ y, (Y.jCutWordCode Dm n h hs).embR ((cellPinProdE Y hw).symm (cellPairPt S, (a, b))) y *
      codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) y k =
      pairStateBlock Y (hostWireUnit Y) a *
        ∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b) (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k := by
  have hιP : (ιP).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hg : ((zWordCode Y).eOf ≫ (ιP)).hom ∈ (EActY).actual := (EActY).comp_mem (zWordCode Y).he hιP
  have hη : (hostLetterUnit (Y := Y)).hom ∈ (EActY).actual := hostLetterUnit_actual
  have hef : Y.jzCutPosR Dm n h ≫ (Y.jCutCode Dm n h).e = Y.jzCutPosR Dm n h :=
    InducedCategory.hom_ext (Y.jzCutPosHomR_absorb_right Dm n h)
  have hr : (cellPinProdE Y hw).symm (cellPairPt S, (a, b)) =
      ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
        (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b) := by
    rw [Equiv.eq_symm_apply]
    exact jWord_prodE_coord Y hw (cellPairPt S) a b
  have hr' : ((Equiv.refl (oneSlotPt S)).prodCongr (cellKeptEquiv Y Y.jWord)).symm
      (cellPairPt S, (cellPtRead Y).pt (XW) (XW) a b) = (cellPairPt S, (cellKeptEquiv Y ((probeLetters) ⊗
        (probeLetters))).symm ((cellAppendEquiv Y (probeLetters) (probeLetters)).symm (a, b))) := rfl
  refine (congrArg (fun x => ∑ y, (Y.jCutWordCode Dm n h hs).embR x y *
    codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) y k) (hr.trans hr')).trans ?_
  have e2 := CellWordCode.embR_codeReadR_unitFirst (Y.jCutWordCode Dm n h hs) (zWordCode Y) hη hg
    (Y.jzCutPosR_unitFirst Dm n h hread hm) hef (cellPairPt S)
    (fun a' => probeLetters_passBlock_fix Y hη a' ()) a b k
  kernel_exact e2.trans (congrArg (· * ∑ w,
    pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b) (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
      (zWordCode Y).embR (cellPairPt S, w) k) (unitLegL_hostLetterUnit Y a))

set_option maxHeartbeats 2200000 in
/-- The column of the second position map through the legs at the cut. -/
theorem jzCutPosR_column_legs_cut (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (s : ℂ) (k : (zWordCode Y).codeR.H) :
    ∑ y, codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) y k •
        ∑ w, (Y.jCutWordCode Dm n h hs).embR w y • (s • cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w)) =
      (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (((cSY) * s) • ∑ b,
        (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b) (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k) • cellMidL Y (cellLegL Y Y.jHostChartW) b) := by
  kernel_exact mid_column_unitFirst (Y.jCutWordCode Dm n h hs).embR (cellPinProdE Y hw) (cellPairPt S)
    (supportLeg (cellWvB Y) (cellPairPt S) (cellLegRChart Y Y.jHostChartW))
    (cellMidL Y (cellLegL Y Y.jHostChartW)) (fun w => s • cellPinAct Y
      (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w))
    s (cSY) (hostChartScale_ne_zero Y) (fun w => cellPinAct_legForm Y hw s w)
    (fun y => codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h) y k)
    (pairStateBlock Y (hostWireUnit Y))
    (fun b => ∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
          (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k)
    (Y.jzCutPosR_column Dm n h hs hr hm hw k) (jHostChartW_supportLeg_unit Y (jHostChartW_actual Y))

end RNatCell
end SymPlGH.Evaluation.Odd.Record
