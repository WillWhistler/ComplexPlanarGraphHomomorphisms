module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentEndW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinSlide
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandGram
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The total moment of the passed centre at the cell is `hostDB k` (Section 15)

Lemma 15.17 (the closure of the passed centre; the calibration).

For the slices `A_z` of the scaled turned centre on the first head letter: the pin slide (`wvPin_slide_centreHead`),
the label chart `U₀ = fineChartRd` with `U₀ᴴ U₀ = 1` and `E U₀ = U₀` (`fineChartRd_gram`, `strandGram_fineChartRd`) and
the reading at the pins of the closure `turn_cellEndCutPass` give `Σ_z |tr A_z|² = tr (U₀ᴴ D_W U₀)`
(`endMoment_corner_endOnWire`); with the compressed trace equal to the trace of the carrier end cut and the Gram on the
carrier cut range, the total moment is `hostDB k` (`cellsJ_endMoment_trace`, `cellsJ_endMoment_hcut`, the premise
`hcut` of `cellsJOneColumn_of_endMoment`), on either head letter (`centreHead_moment_eq`).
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
  Notation.FPY Notation.EDagY Notation.AWY Notation.endW

/-- **The legs' trace form fixes the label chart**: `E U₀ = U₀` (the rows of `U₀` lie in the probe range). -/
theorem strandGram_fineChartRd : Y.strandGram * fineChartRd Y = fineChartRd Y := by
  ext a p
  rw [Matrix.mul_apply]
  exact (Finset.sum_congr rfl fun a' _ => congrArg (· * fineChartRd Y a' p) (strandGram_eq_probeRange Y a a')).trans
    (probeRange_fineChartRd Y a p)

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- Conjugating an action by a unitary keeps the traces of its opened slices. -/
theorem trace_openedVec_conjAct {K : FrobCode} {X Yq : Type} [Fintype X] [Fintype Yq] [DecidableEq Yq]
    (emb : Matrix X K.H ℂ) (U : Matrix Yq Yq ℂ) (hU : U * Uᴴ = 1) (A : X → Matrix Yq Yq ℂ) (z : K.H) :
    (Codes.openedVec emb (Codes.conjAct U A) z).trace = (Codes.openedVec emb A z).trace := by
  unfold Codes.openedVec
  rw [Codes.sum_smul_conjAct, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ

/-- **The moment of the slices on the second head letter is the moment on the first**: they are conjugated by the
unitary source of the right head (`centreHeadAct_one`), which keeps traces. -/
theorem centreHead_moment_eq (L : CrossLaws (DtS)) (j : Fin 2) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z).trace := by
  fin_cases j
  · rfl
  · have hU := srcMat_unitary Y.M (Charged.keptGradeOf period (Charged.chargeOf period
      (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true))
    have h1 : (AH) 1 = Codes.conjAct (rightHeadSrc (D := D) (period := period)) ((AH) 0) :=
      centreHeadAct_one (Y := Y) (Dt := DtS) rfl _ _
    have e1 : ∀ z, (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 1) z).trace =
        (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z).trace := fun z =>
      (congrArg (fun A => (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb A z).trace) h1).trans
        (trace_openedVec_conjAct (DtS RNatSort.centre).emb _ hU ((AH) 0) z)
    exact Finset.sum_congr rfl fun z _ => congrArg (fun t => star t * t) (e1 z)

/-- **The total moment of the passed centre is the trace of the carrier end cut**: the moment of
the slices on either head letter equals the trace of the carrier end cut of `Y.jFineCut` at `jEndScale` read under
`e`, from the reading at the pins of the closure (`hL`) and the compressed trace of the end cut on the wire twin
(`hDW`). This is the premise `hmom` with `hDm` by definition. -/
theorem cellsJ_endMoment_trace (L : CrossLaws (DtS)) (j : Fin 2)
    (hcard : (Fintype.card (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) : ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card)
    (hL : ∀ a, EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)
        (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a)
    {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (hDW : ((fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) *
      fineChartRd Y).trace =
        (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
        (Matrix.of fun (g y : Lc) => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace :=
  (centreHead_moment_eq Y hper Hg Hz comp kc Dd L j).trans
    ((Y.endMoment_corner_endOnWire (fineChartRd Y) (fineChartRd_gram Y) (Y.strandGram_fineChartRd) hcard _
      (wvPinSlideCoeff Y hper Hg Hz comp kc Dd L) (wvPin_slideCoeff_herm Y hper Hg Hz comp kc Dd L)
      (wvPin_slide_centreHead Y hper Hg Hz comp kc Dd L) hL).trans hDW)

/-- **The total moment of the passed centre at the cell is `hostDB k`** (the premise `hcut` of
`cellsJOneColumn_of_endMoment`), on either head letter, from `hL`, `hDW` and the unit normalization
`k hostDB s_T s_F = n |Y|` (`cellEndMoment_hcut_cell`). -/
theorem cellsJ_endMoment_hcut (L : CrossLaws (DtS)) (j : Fin 2)
    (hcard : (Fintype.card (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) : ℂ) =
      (pair.rightSupport.card : ℂ) * pair.leftSupport.card)
    (hL : ∀ a, EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)
        (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a)
    {Lc : Type} [Fintype Lc] (e : Lc ≃ Y.jFineCut.cHost.Y)
    (hDW : ((fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) *
      fineChartRd Y).trace =
        (Matrix.of fun g y => PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale) (e g) (e y)).trace) {k : ℂ}
    (hk : k * ((Y.hostDB : ℂ) * ((cellVacScale Y.M Y.d true : ℂ) * (cellVacScale Y.M Y.d false : ℂ))) =
      (Y.jCutLawInputsOf.n : ℂ) * Fintype.card Y.jFineCut.cHost.Y) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace = (Y.hostDB : ℂ) * k :=
  Y.cellEndMoment_hcut_cell _ _ (cellsJ_endMoment_trace Y hper Hg Hz comp kc Dd L j hcard hL e hDW) e
    (fun _ _ => rfl) hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
