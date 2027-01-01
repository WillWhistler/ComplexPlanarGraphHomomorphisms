module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentCount
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndCutHcut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnClosureCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndScale
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The total moment of the passed centre at the eigenvalue of the end cut (Lemma 15.17)

See Lemma 15.17.

At the cell, with the comparison codes on the sub-codes of the code of the sorts, the total trace moment of the
passed centre on either fused letter is `d_B k` for `k = endScale n |Y| d_B (s_T s_F)` (`cellsJ_endMoment_eig`):
`cellsJ_endMoment_hcut` with the count of the fine labels (`fineLabel_card`) and `k b s = n T` by construction
(`endScale_mul`), the reading at the pins of the closure of the turned centre (`centreHead_channel_endOnWire`) and the
trace of the end cut on the wire twin from the corner of the end cut at the copied point (`cellsJ_hDW_of_cut`); the
remaining input is the trace of the block of the cut end cut `lact e ≫ E ≫ lact e` at the copied point pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

set_option quotPrecheck false

open scoped Notation.YB Notation.LObjY Notation.FPY Notation.EDagY Notation.AWY Notation.endW Notation.CRc Notation.T0Y
  Notation.EndCY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY Notation.PosEY Notation.CoY

/-- **The fine labels at the copied pin are `|S| |T|` many**: the base word of the fine host is `D_R D_L`, with
coordinates `T × S`. -/
theorem fineLabel_card : (Fintype.card (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) : ℂ) =
    (pair.rightSupport.card : ℂ) * pair.leftSupport.card := by
  have e : Fintype.card (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) =
      Fintype.card (↥pair.leftSupport × ↥pair.rightSupport) := Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  push_cast
  ring

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ

/-- **The total moment of the passed centre is `d_B k` at the eigenvalue of the end cut**: from the
trace of the block at the copied point pair of the cut end cut `lact e ≫ E ≫ lact e`, equal to the trace of the
carrier end cut (`hcut`). -/
theorem cellsJ_endMoment_eig (L : CrossLaws (DtS)) (j : Fin 2)
    (hcut : (probeBlk Y (lact (PosEY) (CoY) ≫ (EndCY) ≫ lact (PosEY) (CoY))).trace =
      (PassedCarrier.mat (Y.jFineCut.cEndCutPass Y.jEndScale)).trace) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
      (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
        (Y.hostDB : ℂ) * endScale Y.jCutLawInputsOf.n (Fintype.card Y.jFineCut.cHost.Y) Y.hostDB
          (cellVacScale Y.M Y.d true * cellVacScale Y.M Y.d false) := by
  have hk := endScale_mul (n := Y.jCutLawInputsOf.n) (T := Fintype.card Y.jFineCut.cHost.Y) (hostDB_pos Y)
    (Nat.mul_pos (cellVacScale_pos Y.M Y.d true) (cellVacScale_pos Y.M Y.d false))
  push_cast at hk
  exact Y.cellsJ_endMoment_hcut hper Hg Hz comp kc Dd L j Y.fineLabel_card
    (fun a => Y.centreHead_channel_endOnWire hper Hg Hz comp kc Dd L a) (Equiv.refl _)
    (Y.cellsJ_hDW_of_cut (Equiv.refl _) hcut) hk

end RNatCell

end SymPlGH.Evaluation.Odd.Record
