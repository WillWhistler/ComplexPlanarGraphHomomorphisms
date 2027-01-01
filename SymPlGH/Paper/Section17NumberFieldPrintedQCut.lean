module

public import SymPlGH.Paper.Section17NumberFieldPrintedQForm
public import SymPlGH.Paper.Section17EntriesQCut
public import SymPlGH.Paper.Section17NumberFieldPrintedQCode

/-!
# Lemma 17.29 (b) at the cut: the local form of the arrays on Clifford summands

At the cut (`I.μ = 2`), at the T-frame of the inputs of the alphabet data (`Fi := cutQTFrameInputsOf Ad`, kept before
`cutQTFrameOf` forgets it), the local matrix of every good unreflected code at every input, pair of tuples of tags and
face label is the sum over the twist of the split Kronecker products of its matrix parts and its bit parts, the bit
parts in the local phase form of the cell of the code (`cutQCode_split_localForm`), and its matrix parts are the
kernels of the twisted moves of `Fi` read one twist at a time (`CutQTFrameInputs.hM₀`, `kernM₀Of_gate`). So every
complex local matrix of a good code has the local form of Lemma 17.27 (`qCode_localForm_at_cut`): summed over the
twist, the kernel of the complex single-twist program of the code (`qTwistProg`) on its matrix slots, at the parities
zero, times its local bit part, with the equations of the gate and the local rows and the fixed exponents of the
cell of the code, read at the bits of the output word followed by those of the input word, and the singleton residual
one; for the reflected codes the program is the mirror (`qCodeRefl_localForm_at_cut`, through `CutQTFrameInputs.hrefl`
and `kern_mirror`). Its entries are complex images of the record field, so algebraic (`isAlgebraic_complexEmbedding_record`); with
the arrays kept, every table of the scheme is its own multiple by one. `qCode_localForm_exists_at_cut` gives the data of
the cut at which this holds, with no premise beyond the inputs of the cut.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary.TypedRecord
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Ordinary SymPlGH.Geometry SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Record
open SymPlGH SymPlGH.Core SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Matrix Kronecker BigOperators

section Cut

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.fJ CutRecordCore.dJ CutRecordCore.fGy CutRecordCore.dGy
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.aG
attribute [local instance] CutRecordCore.fBlk CutRecordCore.dBlk CutRecordCore.nB CutRecordCore.nD
attribute [local instance] CutQCoords.dec CutQCoords.grp CutQCoords.deq CutQCoords.nz
attribute [local instance] CutQTFrameInputs.nzR

open scoped Notation.PRo Notation.PσL SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.PL_q Notation.PSig_2
  Notation.BF Notation.HQ Notation.GG Notation.PΦ_2 Notation.HS Notation.PEx_2 Notation.PGr_2
open scoped Notation.CC Notation.QSQ Notation.QSA Notation.RdF Notation.FamR Notation.QBfG_2

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀} {I : CutRecordInputs T} {hμ : I.μ = 2}
  {extra : Finset ℂ} {R : PhysRecordField P (physCover T extra)} {G : CutQGauge I hμ R}
  (d : CutQSplitDataG I hμ R G)

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The local form of the local matrices of the good codes at the cut** (Lemma 17.29 (b), Clifford summands): at
every input `G'`, tuples of tags `a`, `b` and face label `x`, the complex local matrix of every good unreflected code
`o` at its index read off the configuration is, summed over the twist, the kernel of the complex single-twist program
of the code (the twisted moves of the T-frame of the inputs) on its matrix slots times its local bit part, with the
equations of the gate and the local rows and the fixed exponents of the cell of the code, and the singleton residual
one. -/
theorem qCode_localForm_at_cut (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) (G' : NonemptyConnectedPublicGraphInput)
    (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀)
    (o : QCodeAtom (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)) (hcup : CupAtLetter PRo o)
    (hgood : CodeGood (T := physTables T R) (N := Lf.period) (false, o)) (hsort : SortReaders PRo o)
    (y : WordIdx (CC).dQ (qOutQ PRo (false, o))) (w : WordIdx (CC).dQ (qInpQ PRo (false, o))) :
    R.L.complexEmbedding (qMatUE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit)
        (fun t pa => (QBfG G') t pa.1)
        (fun (y' : CompiledLetter Lf.period) (l m : I.J₀) (g : Fin 2) =>
          qRelCupε PRo (sOf_dualL PRo) (CC).Cq.μx (CC).spS (CC).crd (K := R.L.K) Rd.rdS (CC).εS y' l m g)
        R.σ a b x ⟨(false, o), qIdxCode I.tagTr I.lineR (E := fun _ => Unit) (fun _ _ => ())
          (cupSecC PRo Ec.εCup) (List.ofFn a, List.ofFn b) x (false, o)⟩ y w) =
      ∑ τ : Fin 2,
        kern 0 ((qTwistProg (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).Tab
            (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).TabS
            (tabOfProgramAt (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).tabQ (Fintype.equivFin I.J₀ x))
            (List.ofFn a, List.ofFn b)
            (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o τ).map
            (moveMapEntries R.L.complexEmbedding))
          (qLocalIdx (sOf PRo) (CC).spS _ y).1 (qLocalIdx (sOf PRo) (CC).spS _ w).1 *
        localBitPart
          (qEqn (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (false, o))
            (fun τ' => qFlagged (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o
              ∨ τ' = 0) τ)
          (qFx (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (false, o)) τ)
          (1 : Matrix Unit Unit ℂ) (qLocalIdx (sOf PRo) (CC).spS _ y).2 (qLocalIdx (sOf PRo) (CC).spS _ w).2 := by
  obtain ⟨hsplit, hloc⟩ := cutQCode_split_localForm (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
    (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
    (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (gR := gRZ T R I.toCutPalData.Z)
    (hgR := gRZ_rRealB I.toCutPalData T R) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
    (tagTr := I.tagTr) (lineR := I.lineR) (C := CC) (sec := QSQ) (rS := d.rS)
    (hμ := (HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS) (hA := (HQ).qCoordsQ_μ_even PRo PσL d.hlA2 d.hlX2 HS)
    (hXo := (HQ).qCoordsQ_μ_odd PRo PσL d.hlA2 d.hlX2 HS) (hL := (HQ).qCoordsQ_μ_line PRo PσL d.hlA2 d.hlX2 HS)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
    (offK := fun _ => physLineOff T R I.lineR d.gl) (uEt := d.uEt)
    (hpar := fun G' t a b c j i y h => cutQ_hpar (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      (lineR := I.lineR) (C := CC) (Ggen := d.Ggen) (Γ := d.Γ) (Γc := d.Γc) (γ := d.γ) (gl := d.gl)
      (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := d.rS)
      d.hPa.hs d.hPa.hγ d.hPa.hgl0 d.hPa.hl d.hPa.hΓP d.hPa.hΨF d.hPL.hLG d.hPa.hzc G' t a b c j i y h)
    (Q := cutQEpsSplitOf d) (offK₀ := physLineOff T R I.lineR d.gl) (hoffK := fun _ => rfl) (uC := d.uC)
    (huC := d.huC) (εCup := Ec.εCup) (rdS := Rd.rdS) (hW := Rd.hW) (hdual := Rd.hdual) (h0 := Rd.h0)
    (hσc := R.hσ) (hRI := hRI) (hrS := d.hrS) G' a b x (false, o) hgood
  refine (congrArg (fun M => R.L.complexEmbedding (M y w)) hsplit).trans ?_
  refine map_sum_krW_localBitPart 0 (sOf PRo) (CC).spS (cutQNb T R BF I.Pp GG CC)
    (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS)) R.L.complexEmbedding (sqrtNegOne R.f)
    hRI _ _ _ hloc _ _ (fun τ y' w' => ?_) y w
  have hk := (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).hM₀ G' a b x o hcup hgood hsort τ y' w'
  rw [kernM₀Of_gate] at hk
  refine hk.trans ?_
  congr

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The local form of the local matrices of the reflected good codes at the cut** (Lemma 17.29 (b), Clifford
summands): at every input `G'`, tuples of tags `a`, `b` and face label `x`, the complex local matrix of every good unreflected code
`o` at its index read off the configuration is, summed over the twist, the kernel of the complex single-twist program
of the code (the twisted moves of the T-frame of the inputs), mirrored, on its matrix slots times its local bit part, with the
equations of the gate and the local rows and the fixed exponents of the cell of the code, and the singleton residual
one. -/
theorem qCodeRefl_localForm_at_cut (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) (G' : NonemptyConnectedPublicGraphInput)
    (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀)
    (o : QCodeAtom (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)) (hcup : CupAtLetter PRo o)
    (hgood : CodeGood (T := physTables T R) (N := Lf.period) (false, o)) (hsort : SortReaders PRo o)
    (y : WordIdx (CC).dQ (qOutQ PRo (true, o))) (w : WordIdx (CC).dQ (qInpQ PRo (true, o))) :
    R.L.complexEmbedding (qMatUE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit)
        (fun t pa => (QBfG G') t pa.1)
        (fun (y' : CompiledLetter Lf.period) (l m : I.J₀) (g : Fin 2) =>
          qRelCupε PRo (sOf_dualL PRo) (CC).Cq.μx (CC).spS (CC).crd (K := R.L.K) Rd.rdS (CC).εS y' l m g)
        R.σ a b x ⟨(true, o), qIdxCode I.tagTr I.lineR (E := fun _ => Unit) (fun _ _ => ())
          (cupSecC PRo Ec.εCup) (List.ofFn a, List.ofFn b) x (true, o)⟩ y w) =
      ∑ τ : Fin 2,
        kern 0 ((mirror R.σ (qTwistProg (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).Tab
            (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).TabS
            (tabOfProgramAt (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).tabQ (Fintype.equivFin I.J₀ x))
            (List.ofFn a, List.ofFn b)
            (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o τ)).map
            (moveMapEntries R.L.complexEmbedding))
          (qLocalIdx (sOf PRo) (CC).spS _ y).1 (qLocalIdx (sOf PRo) (CC).spS _ w).1 *
        localBitPart
          (qEqn (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (true, o))
            (fun τ' => qFlagged (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o
              ∨ τ' = 0) τ)
          (qFx (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (true, o)) τ)
          (1 : Matrix Unit Unit ℂ) (qLocalIdx (sOf PRo) (CC).spS _ y).2 (qLocalIdx (sOf PRo) (CC).spS _ w).2 := by
  obtain ⟨hsplit, hloc⟩ := cutQCode_split_localForm (T := T) (R := R) (F := BF) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
    (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
    (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (gR := gRZ T R I.toCutPalData.Z)
    (hgR := gRZ_rRealB I.toCutPalData T R) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
    (tagTr := I.tagTr) (lineR := I.lineR) (C := CC) (sec := QSQ) (rS := d.rS)
    (hμ := (HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS) (hA := (HQ).qCoordsQ_μ_even PRo PσL d.hlA2 d.hlX2 HS)
    (hXo := (HQ).qCoordsQ_μ_odd PRo PσL d.hlA2 d.hlX2 HS) (hL := (HQ).qCoordsQ_μ_line PRo PσL d.hlA2 d.hlX2 HS)
    (hsec0 := fun x t hx => (HQ).qSecQ_eq_zero PRo PσL d.hlA2 d.hlX2 HS x t hx)
    (offK := fun _ => physLineOff T R I.lineR d.gl) (uEt := d.uEt)
    (hpar := fun G' t a b c j i y h => cutQ_hpar (T := T) (R := R) (Pp := I.Pp) (gg := GG) (C₀ := I.C)
      (O := cutOpsB I.toCutPalData) (hO := I.hO) (RQℓ := I.toCutPalData.RQl) (hRQℓ := RQl_rRealB I.toCutPalData)
      (RQ := I.RQ) (h_rq := RQ_rRealB I.toCutPalData) (hzero := rReal_zero_cutPalB I.toCutPalData) (e := I.e)
      (lineR := I.lineR) (C := CC) (Ggen := d.Ggen) (Γ := d.Γ) (Γc := d.Γc) (γ := d.γ) (gl := d.gl)
      (sec := fun x t => (QSQ) x t + (QSA) x t) (rS := d.rS)
      d.hPa.hs d.hPa.hγ d.hPa.hgl0 d.hPa.hl d.hPa.hΓP d.hPa.hΨF d.hPL.hLG d.hPa.hzc G' t a b c j i y h)
    (Q := cutQEpsSplitOf d) (offK₀ := physLineOff T R I.lineR d.gl) (hoffK := fun _ => rfl) (uC := d.uC)
    (huC := d.huC) (εCup := Ec.εCup) (rdS := Rd.rdS) (hW := Rd.hW) (hdual := Rd.hdual) (h0 := Rd.h0)
    (hσc := R.hσ) (hRI := hRI) (hrS := d.hrS) G' a b x (true, o) (codeGood_of_snd rfl hgood)
  refine (congrArg (fun M => R.L.complexEmbedding (M y w)) hsplit).trans ?_
  refine map_sum_krW_localBitPart 0 (sOf PRo) (CC).spS (cutQNb T R BF I.Pp GG CC)
    (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS)) R.L.complexEmbedding (sqrtNegOne R.f)
    hRI _ _ _ hloc _ _ (fun τ y' w' => ?_) y w
  have hr := congrFun (congrFun ((cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).hrefl G' a b x o τ) y') w'
  have hk := (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).hM₀ G' a b x o hcup hgood hsort τ w' y'
  rw [kernM₀Of_gate] at hk
  have hskel := qTwistProg_skel (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).Tab
    (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).TabS
    (tabOfProgramAt (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).tabQ (Fintype.equivFin I.J₀ x))
    (List.ofFn a, List.ofFn b) (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o τ
  have hrw := inRange_widthOut_of_skel _ _ hskel.symm (strandLen (sOf PRo) (qInpQ PRo (false, o)))
  have hin := hrw.1.mp ((cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).hrange (Fintype.equivFin I.J₀ x)
    (List.ofFn a, List.ofFn b) o)
  have hwd := hrw.2.symm.trans ((cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).hwidth (Fintype.equivFin I.J₀ x)
    (List.ofFn a, List.ofFn b) o)
  refine hr.trans ((congrArg R.σ hk).trans ?_)
  by_cases hg : qFlagged (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o ∨
    τ = 0
  · rw [if_pos hg]
    exact (congrArg R.σ (if_pos hg)).trans (kern_mirror 0 R.σ _ hin
      (toListS (sOf PRo) (qInpQ PRo (false, o)) y') (toListS (sOf PRo) (qOutQ PRo (false, o)) w')
      (length_toListS _ _ _) ((length_toListS _ _ _).trans hwd.symm)).symm
  · rw [if_neg hg]
    exact (congrArg R.σ (if_neg hg)).trans (map_zero R.σ)

open Classical in
/-- **The local form of the local matrices of the good codes at the cut**, as a property of the data of the cut: the
conclusion of `qCode_localForm_at_cut` at every input, pair of tuples of tags, face label, good unreflected code and
entry. -/
def QCodeLocalFormAt (_hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) : Prop :=
  ∀ (G' : NonemptyConnectedPublicGraphInput)
    (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀)
    (o : QCodeAtom (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)) (_hcup : CupAtLetter PRo o)
    (_hgood : CodeGood (T := physTables T R) (N := Lf.period) (false, o)) (_hsort : SortReaders PRo o)
    (y : WordIdx (CC).dQ (qOutQ PRo (false, o))) (w : WordIdx (CC).dQ (qInpQ PRo (false, o))),
    R.L.complexEmbedding (qMatUE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit)
        (fun t pa => (QBfG G') t pa.1)
        (fun (y' : CompiledLetter Lf.period) (l m : I.J₀) (g : Fin 2) =>
          qRelCupε PRo (sOf_dualL PRo) (CC).Cq.μx (CC).spS (CC).crd (K := R.L.K) Rd.rdS (CC).εS y' l m g)
        R.σ a b x ⟨(false, o), qIdxCode I.tagTr I.lineR (E := fun _ => Unit) (fun _ _ => ())
          (cupSecC PRo Ec.εCup) (List.ofFn a, List.ofFn b) x (false, o)⟩ y w) =
      ∑ τ : Fin 2,
        kern 0 ((qTwistProg (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).Tab
            (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).TabS
            (tabOfProgramAt (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).tabQ (Fintype.equivFin I.J₀ x))
            (List.ofFn a, List.ofFn b)
            (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o τ).map
            (moveMapEntries R.L.complexEmbedding))
          (qLocalIdx (sOf PRo) (CC).spS _ y).1 (qLocalIdx (sOf PRo) (CC).spS _ w).1 *
        localBitPart
          (qEqn (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (false, o))
            (fun τ' => qFlagged (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o
              ∨ τ' = 0) τ)
          (qFx (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (false, o)) τ)
          (1 : Matrix Unit Unit ℂ) (qLocalIdx (sOf PRo) (CC).spS _ y).2 (qLocalIdx (sOf PRo) (CC).spS _ w).2

theorem qCode_localFormAt (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) : QCodeLocalFormAt d hRI Rd Ec Ad :=
  fun G' a b x o hcup hgood hsort y w => qCode_localForm_at_cut d hRI Rd Ec Ad G' a b x o hcup hgood hsort y w

open Classical in
/-- **The local form of the local matrices of the reflected good codes at the cut**, as a property of the data of the
cut: the conclusion of `qCodeRefl_localForm_at_cut`. -/
def QCodeReflLocalFormAt (_hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) : Prop :=
  ∀ (G' : NonemptyConnectedPublicGraphInput)
    (a b : Fin (tagCount (PEx G')) → Fin I.D) (x : I.J₀)
    (o : QCodeAtom (PSig).coupons (physTables T R).letters (1 + 2 * Lf.period)) (_hcup : CupAtLetter PRo o)
    (_hgood : CodeGood (T := physTables T R) (N := Lf.period) (false, o)) (_hsort : SortReaders PRo o)
    (y : WordIdx (CC).dQ (qOutQ PRo (true, o))) (w : WordIdx (CC).dQ (qInpQ PRo (true, o))),
    R.L.complexEmbedding (qMatUE PRo (physRoleOf T R) I.tagTr I.lineR (E := fun _ => Unit)
        (fun t pa => (QBfG G') t pa.1)
        (fun (y' : CompiledLetter Lf.period) (l m : I.J₀) (g : Fin 2) =>
          qRelCupε PRo (sOf_dualL PRo) (CC).Cq.μx (CC).spS (CC).crd (K := R.L.K) Rd.rdS (CC).εS y' l m g)
        R.σ a b x ⟨(true, o), qIdxCode I.tagTr I.lineR (E := fun _ => Unit) (fun _ _ => ())
          (cupSecC PRo Ec.εCup) (List.ofFn a, List.ofFn b) x (true, o)⟩ y w) =
      ∑ τ : Fin 2,
        kern 0 ((mirror R.σ (qTwistProg (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).Tab
            (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).TabS
            (tabOfProgramAt (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad).tabQ (Fintype.equivFin I.J₀ x))
            (List.ofFn a, List.ofFn b)
            (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o τ)).map
            (moveMapEntries R.L.complexEmbedding))
          (qLocalIdx (sOf PRo) (CC).spS _ y).1 (qLocalIdx (sOf PRo) (CC).spS _ w).1 *
        localBitPart
          (qEqn (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (true, o))
            (fun τ' => qFlagged (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) (εCup := Ec.εCup) Ad)).qT o
              ∨ τ' = 0) τ)
          (qFx (cutQNb T R BF I.Pp GG CC) (cutQBx T R BF I.Pp GG CC ((HQ).qCoordsQ_μ12 PRo PσL d.hlA2 d.hlX2 HS))
            (qTabQ (tagSteps I.tagTr) (codeTrOf I.lineR)
              (cutQCellFC T R BF I.Pp GG I.tagTr I.lineR CC d.rS (physLineOff T R I.lineR d.gl) d.uC Ec.εCup
                (cutQEpsSplitOf d).εC) x (List.ofFn a, List.ofFn b) (true, o)) τ)
          (1 : Matrix Unit Unit ℂ) (qLocalIdx (sOf PRo) (CC).spS _ y).2 (qLocalIdx (sOf PRo) (CC).spS _ w).2

theorem qCodeRefl_localFormAt (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I) (Rd : CutQCupSecsAt d)
    (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS) : QCodeReflLocalFormAt d hRI Rd Ec Ad :=
  fun G' a b x o hcup hgood hsort y w => qCodeRefl_localForm_at_cut d hRI Rd Ec Ad G' a b x o hcup hgood hsort y w

end Cut

section Exists

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

set_option maxHeartbeats 100000000 in
/-- **Lemma 17.29 (b) at the cut, Clifford summands**: at every presentation of the normal form with record tags and
inputs at the cut whose corners of `A` carry a multiplicity other than one, there are the record field, the gauge, the
split data, the sectors of the cups and the alphabet data of the cut (those of `entriesInternalsQ_at_cut`) at which the
complex local matrix of every good code, unreflected and reflected, has the local form of Lemma 17.27
(`QCodeLocalFormAt`, `QCodeReflLocalFormAt`). -/
theorem qCode_localForm_exists_at_cut {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ1 : I.μ ≠ 1) :
    ∃ (hμ : I.μ = 2) (extra : Finset ℂ) (R : PhysRecordField P (physCover T extra)) (G : CutQGauge I hμ R)
      (d : CutQSplitDataG I hμ R G) (hRI : R.L.complexEmbedding (R.f Complex.I) = Complex.I)
      (Rd : CutQCupSecsAt d) (Ec : CutQCupSectorsAt d) (Ad : CutQTAlphabetData d Rd.rdS),
      QCodeLocalFormAt d hRI Rd Ec Ad ∧ QCodeReflLocalFormAt d hRI Rd Ec Ad := by
  have hμ : I.μ = 2 := I.hμ12.resolve_left hμ1
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGQ₁⟩ :=
    cut_gauge_q_exists_at T I hμ R₁
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsQ T I R₁ V) I.htag fun z hz =>
    (Finset.mem_insert.mp hz).elim (fun h => h ▸ (Complex.isIntegral_I ℚ).isAlgebraic)
      (isAlgebraic_of_mem_cutNumsR T I R₁ V hGQ₁.alg z)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsQ T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGQR : ∀ z ∈ cutNumsQ T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGQR z (Finset.mem_insert_of_mem hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  let G : CutQGauge I hμ R := ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX,
    cutGaugeQ_of_field I hμ R R₁ hGQ₁⟩
  have hE : CutQEntries I R V :=
    ⟨hRf, cutNums_V T I R₁ V hG, fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m, cutNums_U T I R₁ V hG,
      cutNums_C T I R₁ V hG R, fun x b c v => cutNums_Q T I R₁ V hG x b c v,
      fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))),
      fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_entrySet _ i j⟩⟩⟩)), hGQR _ (Finset.mem_insert_self _ _)⟩
  obtain ⟨s, φ, hst⟩ := cut_q_twists_exist T I hμ
  obtain ⟨d⟩ := cutQSplitDataExist_of cut_q_twist_port_laws T I hμ R G hE s φ hst (cutQBitLaws_of_twists I hμ hst R)
  have hRI := hE.hRf _ hE.hIK
  obtain ⟨Rd⟩ := cut_q_cup_secs_exist T I hμ R G d
  obtain ⟨Ec⟩ := cut_q_cup_sectors_exist T I hμ R G d
  obtain ⟨Ad⟩ := cutQTAlphabetDataExist_of (cutQTSlotFramesExist_of_tables cut_qt_slot_tables_exist) T I hμ R hRI G d Rd Ec
  exact ⟨hμ, _, R, G, d, hRI, Rd, Ec, Ad, qCode_localFormAt d hRI Rd Ec Ad, qCodeRefl_localFormAt d hRI Rd Ec Ad⟩

end Exists

end SymPlGH.Paper.Section17
