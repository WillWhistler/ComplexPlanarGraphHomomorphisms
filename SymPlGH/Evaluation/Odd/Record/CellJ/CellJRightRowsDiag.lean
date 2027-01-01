module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJRightRows
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two partial contractions at the copied pin on the sub-code of the comparison code (Lemma 15.17)

See Lemma 15.17.

On a sub-code of the comparison code on the cut range, read on an isometry `v` of its range, the rows of the opened
isometry `embR v` at the copied pin contract against the host unit to `V` times the push-forwards of the two position
maps: `(unitInSecond η)ᴴ (E v) = V (cellJZCutPushD)` and `(unitInFirst η)ᴴ (E v) = V (cellJZCutPushRD)`, with
`V = I₀ E₀` (`jCutPinRows_diag`). These are the readings `h1`, `h2` of the right inclusion leaves.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.ιP Notation.HostY Notation.LamY Notation.EvY
  Notation.VacY Notation.etaY Notation.CoY Notation.ReadsY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
  (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (hE : Y.JCutWireNat Dm) {k : ℕ}
  (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)

/-- **The two partial contractions at the copied pin on a sub-code of the comparison code**:
`(unitInSecond η)ᴴ (E v) = V (cellJZCutPushD)` and `(unitInFirst η)ᴴ (E v) = V (cellJZCutPushRD)`. -/
theorem jCutPinRows_diag {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hPv : pzRows Y = vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) * (vacRowIncl Y)ᴴ) :
    (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))ᴴ *
        cellRowE Y (@HMul.hMul (Matrix (openedIdx S (keptWord Y Y.jWord)) (Fin (Y.jCutWordCode Dm n h
            hs).code.P.rank) ℂ)
          (Matrix (Fin (Y.jCutWordCode Dm n h hs).code.P.rank) (Fin k) ℂ) (Matrix (openedIdx S (keptWord Y
              Y.jWord)) (Fin k) ℂ) _
          (Y.jCutWordCode Dm n h hs).embR Dd.v) hw =
      (vacRowIncl Y * centreRowE Y) * Y.cellJZCutPushD Dm n h hs hE Dd ∧
    (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)))ᴴ *
        cellRowE Y (@HMul.hMul (Matrix (openedIdx S (keptWord Y Y.jWord)) (Fin (Y.jCutWordCode Dm n h
            hs).code.P.rank) ℂ)
          (Matrix (Fin (Y.jCutWordCode Dm n h hs).code.P.rank) (Fin k) ℂ) (Matrix (openedIdx S (keptWord Y
              Y.jWord)) (Fin k) ℂ) _
          (Y.jCutWordCode Dm n h hs).embR Dd.v) hw =
      (vacRowIncl Y * centreRowE Y) * Y.cellJZCutPushRD Dm n h hs hE Dd := by
  have hh := Y.jCutPinRows Dm n h hs hw hr hm hPv
  have hp1 : Y.cellJZCutPushD Dm n h hs hE Dd =
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))ᴴ * (show Matrix (Y.jCutWordCode Dm
          n h hs).codeR.H (Fin k) ℂ from Dd.v) := by
    have c1 := Matrix.conjTranspose_mul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))
    have c2 := Matrix.conjTranspose_conjTranspose (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
    kernel_exact c1.trans (congrArg (fun M => (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm
        n h))ᴴ * M) c2)
  have hp2 : Y.cellJZCutPushRD Dm n h hs hE Dd =
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h))ᴴ * (show Matrix (Y.jCutWordCode
          Dm n h hs).codeR.H (Fin k) ℂ from Dd.v) := by
    have c1 := Matrix.conjTranspose_mul (show Matrix (Fin k) (Y.jCutWordCode Dm n h hs).codeR.H ℂ from Dd.vᴴ)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h))
    have c2 := Matrix.conjTranspose_conjTranspose (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
    kernel_exact c1.trans (congrArg (fun M => (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm
        n h))ᴴ * M) c2)
  have a1 := Matrix.mul_assoc (ComplexRecordData.unitInSecond (pairStateBlock Y (hostWireUnit Y)))ᴴ
    (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw) (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
  have a2 := Matrix.mul_assoc (ComplexRecordData.unitInFirst (pairStateBlock Y (hostWireUnit Y)))ᴴ
    (cellRowE Y (Y.jCutWordCode Dm n h hs).embR hw) (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
  have b1 := Matrix.mul_assoc (vacRowIncl Y * centreRowE Y)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h))ᴴ (show Matrix (Y.jCutWordCode Dm n h
        hs).codeR.H (Fin k) ℂ from Dd.v)
  have b2 := Matrix.mul_assoc (vacRowIncl Y * centreRowE Y)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h))ᴴ (show Matrix (Y.jCutWordCode Dm n
        h hs).codeR.H (Fin k) ℂ from Dd.v)
  refine ⟨?_, ?_⟩
  · have c := (a1.symm.trans (congrArg (fun M => M * (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from
      Dd.v)) hh.1)).trans (b1.trans (congrArg (fun M =>
      (vacRowIncl Y * centreRowE Y) * M) hp1.symm))
    kernel_exact c
  · have c := (a2.symm.trans (congrArg (fun M => M * (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from
      Dd.v)) hh.2)).trans (b2.trans (congrArg (fun M =>
      (vacRowIncl Y * centreRowE Y) * M) hp2.symm))
    kernel_exact c

end RNatCell

end SymPlGH.Evaluation.Odd.Record
