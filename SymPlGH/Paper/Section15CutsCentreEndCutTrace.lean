module

public import SymPlGH.Paper.Section15PiecesCounts

/-!
# Lemma 15.69, the first count at the cell as the trace of the end cut (Step 4 of Section 15.12)

At the cut of a cell, the slices `A_z` of the centre on either head letter (the action of the coordinates of the
centre through the code `KZ` on the wire) have the total moment `Σ_z |tr A_z|²` equal to the trace of the end cut
`x ↦ t₁ κ(t₂, x)` through the controlled cup of the centre on the carrier of the host (`cEndCutPass` at the scale
`k² d_B`), the end cut of Section 15.12, Step 4: the closure of the passed centre read on the legs of the wire twin
(`centreHead_channel_endOnWire`) and the trace of the end cut on the wire twin from its corner at the copied point pair.

* `firstCount_eq_endCutTrace`: **`Σ_z |tr A_z|² = tr E`**, `E` the end cut on the carrier of the host, on either head
  letter;
* `endCutTrace_eq`: **`tr E = d_B k`** at the eigenvalue `k` of the end cut.

Paper: Section 15.12, Step 4 (the end cut) and Step 6 (the first count); Lemmas 15.17(b), 15.69.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Record
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Selection SymPlGH.Evaluation.Symmetric
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record.RNatCell

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

set_option quotPrecheck false

variable (hper : 2 < period) (Hg : CellLetterData Yc Yc.gradeWordCode Yc.gradeLetterPasses)
  (Hz : CellLetterData Yc (zWordCode Yc) (centreLetterPasses Yc)) (comp : Fin 2 → CellSortCode Yc) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Yc (Yc.cellSorts Hg Hz comp (.comp j)).K (Yc.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

set_option hygiene false in
local notation "DtS" => cellCodes Yc (Yc.sortsLeftD hper (Yc.cellSorts Hg Hz comp) kc Dd)

set_option hygiene false in
local notation "AH" => centreHeadAct (Dt := DtS) rfl (centreKappa Yc) (zWordCode Yc).eOf

set_option hygiene false in
local notation "KZ" => (openedNewCodes (DtS) L).family.code (Sum.inr RNatSort.centre)

/-- **The first count at the cell is the trace of the end cut** (Section 15.12, Steps 4 and 6; Lemma 15.69): on either
head letter `j`, the slices `A_z` of the centre have `Σ_z |tr A_z|² = tr E`, with `E` the end cut
`x ↦ t₁ κ(t₂, x)` through the controlled cup of the centre on the carrier of the host at the scale `k² d_B`. -/
theorem firstCount_eq_endCutTrace (L : CrossLaws (DtS)) (j : Fin 2) :
    ∑ z, star (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace *
        (Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) j) z).trace =
      (PassedCarrier.mat (Yc.jFineCut.cEndCutPass Yc.jEndScale)).trace :=
  Yc.cellsJ_endMoment_trace hper Hg Hz comp kc Dd L j Yc.fineLabel_card
    (fun a => Yc.centreHead_channel_endOnWire hper Hg Hz comp kc Dd L a) (Equiv.refl _)
    (Yc.cellsJ_hDW_of_cut (Equiv.refl _) Yc.cellsJ_hbr_cut)

/-- **The trace of the end cut on the carrier of the host is `d_B k`** (Section 15.12, Step 4), `k` the eigenvalue of
the end cut. -/
theorem endCutTrace_eq (L : CrossLaws (DtS)) :
    (PassedCarrier.mat (Yc.jFineCut.cEndCutPass Yc.jEndScale)).trace =
      (Yc.hostDB : ℂ) * endScale Yc.jCutLawInputsOf.n (Fintype.card Yc.jFineCut.cHost.Y) Yc.hostDB
        (cellVacScale Yc.M Yc.d true * cellVacScale Yc.M Yc.d false) :=
  (firstCount_eq_endCutTrace Yc hper Hg Hz comp kc Dd L 0).symm.trans
    (Yc.cellsJ_endMoment_eig hper Hg Hz comp kc Dd L 0 Yc.cellsJ_hbr_cut)

end RNatCell

end SymPlGH.Paper.Section15
