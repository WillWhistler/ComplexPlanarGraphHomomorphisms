module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentLiveChartSlot
public import SymPlGH.Evaluation.Odd.Record.Bent.BentClassTypes
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsMem
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The data of a slot piece at a member from its position law and the reader laws of its vacuum

Lemmas 15.17 and 15.24.

At a central member `d` below an atom `c₀` lying below an incidence, a live piece read through one block on each side
of a vacuum `v` (the position law) has the type of its two positions and the incidence, with `d` below its incidence
and its cut units fixing the piece (`BentCellPremises.pieceUnit_of_posLaw`). With the uncut module laws of the whole
turned actions at `v` and the commutation of the reader cut by `d` with the whole turned actions of `v`, the turned pair
actions of the host at that type satisfy the laws of the host pair carrier
(`RecordVacua.turned_fused_hostPairLaws`): the data of one slot piece at `d` (`BentCellPremises.slotPartsAt_of_posLaw`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

section Bent

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (cell : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_qB_etc
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.baseW
  Notation.rdW

variable {cell Np R' X E}

open scoped Notation.AvB Notation.SAB Notation.Pf Notation.κc Notation.MLt_MRt Notation.PckZ Notation.WTR_WTL

set_option maxHeartbeats 1600000 in
open Classical in
include Np in
/-- **The data of a slot piece at a member from its position law** (Lemma 15.17): at a central member `d` below an atom
`c₀` lying below an incidence `dI`, when the live piece is read through one block `pL` (`pR`) of the vacuum `v`
through the turned left (right) action and killed by the others, the whole turned actions satisfy their uncut module
laws at `v`, and the reader cut by `d` commutes with the whole turned actions of `v`, the type `(v, pL, pR, dI)` gives
the data of the piece at `d`. -/
theorem BentCellPremises.slotPartsAt_of_posLaw (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : (SAB).IsAtom c₀) {d : (Rb).Reg → (Ib).L.K} (hdc : (Rb).prod d c₀ = d) (hdC : (Rb).IsCentral d)
    (dI : B.Cw.Inc) (hdI : (Rb).prod c₀ (B.Cw.z dI) = c₀) (p : Fin (Ib).datum.slotMatePieces) (v : B.Cw.vacua.V)
    (hW : ((B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v) ▷ (⟨[dW]⟩ : RecordDatum.WordCat (lawsb))) ≫ WTR v =
          (α_ _ _ _).hom ≫ (B.Cw.vacua.rH v ◁ WTR v) ≫ WTR v ∧
        ((⟨[(Rb).dual dW]⟩ : RecordDatum.WordCat (lawsb)) ◁ (B.Cw.vacua.rX v v ≫ B.Cw.vacua.rM v)) ≫ WTL v =
          (α_ _ _ _).inv ≫ (WTL v ▷ B.Cw.vacua.rH v) ≫ WTL v)
    (hRL : RecordDatum.ocut (Rb) d (rdW p) ≠ 0 → (B.Cw.vacua.rH v ◁ PckZ d p) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) =
        RecordVacua.wholeFusedLact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) ≫ PckZ d p)
    (hRR : RecordDatum.ocut (Rb) d (rdW p) ≠ 0 → (PckZ d p ▷ B.Cw.vacua.rH v) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) =
        RecordVacua.wholeFusedRact B.bp B.ξ v B.hH (B.Fl.side dW (base := baseW) p) ≫ PckZ d p)
    (hpos : RecordDatum.ocut (Rb) d (rdW p) ≠ 0 → ∃ pL pR : B.Cw.vacua.ι v,
      (∀ k : B.Cw.vacua.ι v,
        PckZ d p ≫ (λ_ _).inv ≫ ((B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k) ▷ _) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) p)) = if k = pL then PckZ d p else 0) ∧
      (∀ k : B.Cw.vacua.ι v,
        PckZ d p ≫ (ρ_ _).inv ≫ (_ ◁ (B.Cw.vacua.rU v ≫ B.Cw.vacua.rQ v k)) ≫
          RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ v k B.hH
            (B.Fl.side dW (base := baseW) p)) = if k = pR then PckZ d p else 0)) :
    B.SlotPartsAt hc d p := by
  intro ha
  obtain ⟨pL, pR, hL, hR⟩ := hpos ha
  obtain ⟨hinc, hu⟩ := B.pieceUnit_of_posLaw hc hdc hdC v dI hdI p ha pL pR hL hR
  refine ⟨⟨v, pL, pR, dI⟩, hinc, ?_⟩
  obtain ⟨h4, h5⟩ := hu
  have hκ := RecordDatum.centralCutFamily_wordCentral (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc)
  have h1 := RecordDatum.RecordVacua.turnedContractLaws_of_whole (WireCell.record_laws B.hC) B.hbp hκ v B.hH pL pR
    (congrArg ((κc) _ ≫ ·) hW.1) (congrArg ((κc) _ ≫ ·) hW.2)
  have h2 := congrArg ((κc) _ ≫ ·) (RecordVacua.turnedLact_law_of_whole (WireCell.record_laws B.hC) B.hbp v pL B.hH
    (B.Fl.side dW (base := baseW) p) (hRL ha))
  have h3 := congrArg ((κc) _ ≫ ·) (RecordVacua.turnedRact_law_of_whole (WireCell.record_laws B.hC) B.hbp v pR B.hH
    (B.Fl.side dW (base := baseW) p) (hRR ha))
  exact RecordDatum.RecordVacua.turned_fused_hostPairLaws (WireCell.record_laws B.hC) B.hbp hκ B.hC.cupCap v
    (B.hbpw _) B.hH pL pR (B.Fl.side dW (base := baseW) p) h1 h2 h3
    (congrArg ((κc) _ ≫ ·) h4) (congrArg ((κc) _ ≫ ·) h5)

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
