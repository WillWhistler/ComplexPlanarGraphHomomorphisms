module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInputs
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The positions and carriers at a corner of the bend datum from the laws of the turned pair actions

Section 15, Lemmas 15.16, 15.17 and 15.19.

At a corner `c₀` read as `1`, with types of the selected pieces (`RNatCell.BentCellPremises.PieceTypes`), one position,
the incidence of the corner type, suffices. The host of the type of each piece is a carrier of its fused pair word
(`RecordDatum.RecordVacua.hostPairCarrier`), read through the block cuts. It acts on the fused pair word by the turned
pair actions (`RecordDatum.RecordVacua.turnedFusedLact`, `turnedFusedRact`, Lemma 15.17): on one letter each block
passes the letter and acts on it, the second block first. When these actions of every piece live at `c₀` satisfy their
laws with the cut reader carried to the pair after the cut by that incidence (`RNatCell.BentCellPremises.TurnedLaws`),
this gives the positions and carriers at `c₀` (`RNatCell.BentCellPremises.hostParts`), hence at every corner
(`RNatCell.BentCellPremises.cornerParts_of_turnedLaws`). Those laws follow from the contraction identities of the
turned one-letter actions after that cut and the commutation of the cut reader carried to the pair with both actions,
the cut units of the blocks acting as the identity by the choice of the types
(`RNatCell.BentCellPremises.turnedLaws_of_parts`).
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
  SymPlGH.Evaluation.Odd.Record.Notation.WFPB Notation.Rb Notation.lawsb Notation.wW Notation.dW Notation.HW
  Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK Notation.Pf Notation.κc Notation.MLk_MRk Notation.Pck

include Np in
/-- **The positions and carriers at a corner from the laws of the turned pair actions** (Section 15
and Lemma 15.17): one
position, the incidence of the corner type; at each piece the host of its type as the carrier of its
fused pair word, read through the block cuts of its two blocks. -/
def BentCellPremises.hostParts (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    (c₀ : (Rb).Reg → (Ib).L.K)
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (hL : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) (tyK a).1 (tyK a).2.1 (tyK a).2.2.1 (MLk a) (MRk a) (Pck a)) :
    BentCornerParts B c₀ hc (B.pieceTy hP hc hζ) where
  hlive := B.prod_inc_pieceTy hP hc hζ
  np := 1
  z := fun _ => B.Cw.vacua.wholeLifts.inc (B.cornerType hc)
  hzl := fun _ => B.cornerInc_letterCentral hc
  hzz := fun _ => B.cornerInc_idem hc
  hsum := by rw [Fin.sum_univ_one]
  hzw := fun _ => B.cornerInc_idem hc
  K := fun _ a => B.Cw.vacua.hostPairCarrier (P := Pf a) (tyK a).1 (tyK a).2.1 (tyK a).2.2.1 (MLk a) (MRk a)
  ρL := fun _ a => B.Cw.vacua.rQ (tyK a).1 (tyK a).2.1
  ρR := fun _ a => B.Cw.vacua.rQ (tyK a).1 (tyK a).2.2.1
  hcar := fun a ha =>
    ⟨fun _ => (hL a ha).laws_at, fun _ => (hL a ha).reads (WireCell.record_laws B.hC), fun _ => (hL a ha).readerMap⟩

include Np in
/-- **The positions and carriers at every corner from the laws of the turned pair actions**
(Section 15 and Lemma 15.17). -/
theorem BentCellPremises.cornerParts_of_hostLaws (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    (hL : ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC)
        (Set.range wemb)).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (a : Fin (Ib).datum.slotMatePieces),
      ocut (Rb) c₀ (rdW a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) (tyK a).1 (tyK a).2.1 (tyK a).2.2.1 (MLk a) (MRk a) (Pck a)) :
    B.CornerParts :=
  fun c₀ hc hζ => ⟨_, ⟨B.hostParts hP c₀ hc hζ (hL c₀ hc hζ)⟩⟩

include Np in
/-- **The laws of the turned pair actions at every corner** (Section 15 and Lemma 15.17): at every corner
read as `1` and every piece live there, the turned pair actions of the host of the type of the piece, the left one
cut by its block `i` and the right one by its block `j`, satisfy the laws of the host carrier with the cut reader
carried to the pair, after the cut by the incidence of the corner type. -/
def BentCellPremises.TurnedLaws (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes) : Prop :=
  ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) c₀ (rdW a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) (tyK a).1 (tyK a).2.1 (tyK a).2.2.1 (MLk a) (MRk a) (Pck a)

include Np in
/-- **The positions and carriers at every corner from the laws of the turned pair actions**
(Section 15 and Lemma 15.17). -/
theorem BentCellPremises.cornerParts_of_turnedLaws (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    (hK : B.TurnedLaws hP) : B.CornerParts :=
  B.cornerParts_of_hostLaws hP hK

set_option maxHeartbeats 1600000

set_option maxHeartbeats 200000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
