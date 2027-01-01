module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentHDW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentCount
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The total moment from the block of the corner of the end cut at the copied point pair (Lemma 15.17)

See Lemma 15.17.

The trace at the copied point pair of a matrix on the pairs of points is the trace of its block over that pair
(`sum_diag_eq_trace_pointBlock`), and the trace is invariant under reindexing (`trace_of_equiv`). So the premise `h4`
of `cellsJ_hDW` is the equality of the trace of the block of the corner `G E G†` of the end cut at the copied point
pair with the trace of the carrier end cut (`cellsJ_h4_of_trace`); when that block is the compression `G₀ᴴ E₀ G₀` of the
block of `E` by a coisometry, it is the trace of `E₀` (`cellsJ_cornerTrace_of_compress`). Through
`cellsJ_endMoment_hcut` the total moment of the passed centre is `hostDB k` (`cellsJ_endMoment_hcut_of_trace`).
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
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors
open ResolvedChargedData
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.FPY Notation.EDagY Notation.AWY Notation.endW Notation.CRc Notation.T0Y Notation.EndCY


omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The trace of a matrix on pairs at a point is the trace of its block over the point. -/
theorem sum_diag_eq_trace_pointBlock {T A : Type} [Fintype T] [DecidableEq T] [Fintype A] (t₀ : T)
    (F : Matrix (T × A) (T × A) ℂ) : ∑ g, F (t₀, g) (t₀, g) = (pointBlock t₀ F).trace := by
  simp only [Matrix.trace, Matrix.diag, pointBlock_apply]

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The trace is invariant under a reindexing of the coordinates. -/
theorem trace_of_equiv {Lc Z : Type} [Fintype Lc] [Fintype Z] (e : Lc ≃ Z) (M : Matrix Z Z ℂ) :
    (Matrix.of fun g y => M (e g) (e y)).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
  exact e.sum_comp (fun z => M z z)

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The trace of a compression by a coisometry: `tr (G₀ᴴ M G₀) = tr M` when `G₀ G₀ᴴ = 1`. -/
theorem trace_compress_coiso {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] (G₀ : Matrix A B ℂ)
    (hG : G₀ * G₀ᴴ = 1) (M : Matrix A A ℂ) : (G₀ᴴ * M * G₀).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hG, Matrix.one_mul]

/-- **The premise `h4` of `cellsJ_hDW` from the trace of the block** of the corner `G E G†` of the end cut at the
copied point pair. -/
theorem cellsJ_h4_of_trace {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (h0 : (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    ∑ g, (CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)) (T0Y, g) (T0Y, g) =
      (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace :=
  (sum_diag_eq_trace_pointBlock _ _).trans (h0.trans (trace_of_equiv e _).symm)

/-- **The trace of the block of the corner of the end cut** from the block lemma (the block of `G φ G†` at the copied
point pair is the compression `G₀ᴴ φ₀ G₀` of the block `φ₀` of `φ` by a coisometry) and the trace of the block of the
end cut on the cell carrier. -/
theorem cellsJ_cornerTrace_of_compress {A : Type} [Fintype A] [DecidableEq A] (M₀ : Matrix A A ℂ)
    (G₀ : Matrix A (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) ℂ) (hG : G₀ * G₀ᴴ = 1)
    (hblk : pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y))) =
      G₀ᴴ * M₀ * G₀)
    (hE : M₀.trace = (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace :=
  (congrArg Matrix.trace hblk).trans ((trace_compress_coiso G₀ hG M₀).trans hE)

/-- **The premise `hDW` of the total moment from the trace of the block of the corner of the end cut.** -/
theorem cellsJ_hDW_of_trace {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (h0 : (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    ((fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) *
      fineChartRd Y).trace =
        (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace :=
  Y.cellsJ_hDW e (Y.cellsJ_h4_of_trace e h0)

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ


/-- **The total moment of the passed centre at the cell is `hostDB k`** (Lemma 15.17), on either head
letter, from `hL`, the unit normalization `hk` and the trace of the block of the corner of the end cut at the copied
point pair. -/
theorem cellsJ_endMoment_hcut_of_trace (L : CrossLaws (DtS)) (j : Fin 2)
    (hcard : (Fintype.card (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) : ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card)
    (hL : ∀ a, EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)
        (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a)
    {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (h0 : (pointBlock (T0Y) ((CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) {k : ℂ}
    (hk : k * ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ))) =
      (Y.jCutLawInputsOf.n : ℂ) * Fintype.card Y.jFineCut.cHost.Y) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace = (Y.hostDB : ℂ) * k :=
  Y.cellsJ_endMoment_hcut hper Hg Hz comp kc Dd L j hcard hL e (Y.cellsJ_hDW_of_trace e h0) hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
