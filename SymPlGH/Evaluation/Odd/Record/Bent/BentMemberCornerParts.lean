module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.EntryBentInputs
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The positions and carriers at a corner with the types of the pieces at the members below it
(Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

As `BentCornerParts`, with the type of each piece given at every member `e` below the corner `c₀` (`Mb c₀ e`) and the
carriers read with the reader cut by the member (`RNatCell.BentCornerPartsMem`). The positions stay at the corner:
central idempotents passing every letter, summing to the incidence of the corner type. With the types of
`BentCellPremises.PieceTypesMem` one position suffices, and the laws of the turned pair actions at the members give
the positions and carriers at every corner (`BentCellPremises.hostPartsMem`,
`BentCellPremises.cornerPartsMem_of_turnedLawsMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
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
open scoped Notation.SAB Notation.tyKm Notation.Pf Notation.κf

set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 400000
include Np in
/-- **The positions and carriers at a corner with types at the members below it** (Lemmas 15.17 and 15.24): at an atom
`c₀` of the scalars passing the embedded letters, with types `tyM e he` of the pieces at each member `e` below `c₀`,
every piece live at `e` with `e` below the incidence of its type, central idempotent positions passing every letter,
below the incidence of the corner type and summing to it, and at each member carriers of the fused pair words of the
pieces on which the host of the type of each piece reads its turned pair actions, the reader cut by the member carried
to the pair a carrier map. -/
structure BentCornerPartsMem (B : BentCellPremises cell Np R' X E) (c₀ : (Rb).Reg → (Ib).L.K) (hc : (SAB).IsAtom c₀)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (tyM : ∀ e, Mb c₀ e → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) where
  hlive : ∀ e (he : Mb c₀ e) a, ocut (Rb) e (rdW a) ≠ 0 → (Rb).prod e (B.Cw.vacua.wholeLifts.inc (tyM e he a)) = e
  np : ℕ
  z : Fin np → (Rb).Reg → (Ib).L.K
  hzl : ∀ c, (Rb).LetterCentral (lawsb) (z c)
  hzz : ∀ c, (Rb).prod (z c) (z c) = z c
  hsum : ∑ c, z c = B.Cw.vacua.wholeLifts.inc (B.cornerType hc)
  hzw : ∀ c, (Rb).prod (z c) (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) = z c
  K : ∀ e, Mb c₀ e → Fin np → ∀ a, PairCarrier (Pf a)
  ρL : ∀ e (he : Mb c₀ e) c a, B.Cw.vacua.rH (tyKm a).1 ⟶ (K e he c a).BL
  ρR : ∀ e (he : Mb c₀ e) c a, B.Cw.vacua.rH (tyKm a).1 ⟶ (K e he c a).BR
  hcar : ∀ e (he : Mb c₀ e) a, ocut (Rb) e (rdW a) ≠ 0 →
    (∀ c, (K e he c a).LawsAt (κf c)) ∧
    (∀ c, (K e he c a).Reads (κf c)
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyKm a).1 (tyKm a).2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyKm a).1 (tyKm a).2.2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyKm a).1 (tyKm a).2.1)
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyKm a).1 (tyKm a).2.2.1)
      (B.Cw.vacua.rU (tyKm a).1 ≫ B.Cw.vacua.rQ (tyKm a).1 (tyKm a).2.1)
      (B.Cw.vacua.rU (tyKm a).1 ≫ B.Cw.vacua.rQ (tyKm a).1 (tyKm a).2.2.1)
      (B.Cw.vacua.rQ (tyKm a).1 (tyKm a).2.1) (B.Cw.vacua.rQ (tyKm a).1 (tyKm a).2.2.1) (ρL e he c a) (ρR e he c a)) ∧
    ∀ c, (K e he c a).ReaderMap (κf c)
      (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))
set_option genInjectivity true
set_option genSizeOfSpec true
set_option maxHeartbeats 200000

include Np in
/-- **The positions and carriers at every corner read as `1`, with types at the members below it.** -/
def BentCellPremises.CornerPartsMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀), ∑ i, (Rb).reading i * c₀ i = 1 →
    ∃ tyM, Nonempty (BentCornerPartsMem B c₀ hc Mb tyM)

set_option hygiene false in
local notation "tyKt" a:max => B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc) a

open scoped Notation.κc

set_option hygiene false in
local notation "MLk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyKt a).1 (tyKt a).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
local notation "MRk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyKt a).1 (tyKt a).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
local notation "PckE" a:max => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) e (rdW a)) ≫ RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))

include Np in
/-- **The positions and carriers at a corner from the laws of the turned pair actions at the
members** (Lemmas 15.17 and 15.24): one position, the incidence of the corner type; at each member
and piece the host of its type at the member as
the carrier of its fused pair word, read through the block cuts of its two blocks. -/
def BentCellPremises.hostPartsMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    (c₀ : (Rb).Reg → (Ib).L.K) (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1)
    (hL : ∀ e (he : Mb c₀ e) a, ocut (Rb) e (rdW a) ≠ 0 →
      B.Cw.vacua.HostPairLaws (P := Pf a) (κc) (tyKt a).1 (tyKt a).2.1 (tyKt a).2.2.1 (MLk a) (MRk a) (PckE a)) :
    BentCornerPartsMem B c₀ hc Mb (fun e he => B.pieceTyMem Mb vsel hP hc hζ he) where
  hlive := fun e he _ ha => (B.pieceTyMem_spec Mb vsel hP hc hζ he ha).2.1
  np := 1
  z := fun _ => B.Cw.vacua.wholeLifts.inc (B.cornerType hc)
  hzl := fun _ => B.cornerInc_letterCentral hc
  hzz := fun _ => B.cornerInc_idem hc
  hsum := by rw [Fin.sum_univ_one]
  hzw := fun _ => B.cornerInc_idem hc
  K := fun e he _ a => B.Cw.vacua.hostPairCarrier (P := Pf a) (tyKt a).1 (tyKt a).2.1 (tyKt a).2.2.1 (MLk a) (MRk a)
  ρL := fun e he _ a => B.Cw.vacua.rQ (tyKt a).1 (tyKt a).2.1
  ρR := fun e he _ a => B.Cw.vacua.rQ (tyKt a).1 (tyKt a).2.2.1
  hcar := fun e he a ha =>
    ⟨fun _ => (hL e he a ha).laws_at, fun _ => (hL e he a ha).reads (WireCell.record_laws B.hC),
      fun _ => (hL e he a ha).readerMap⟩

include Np in
/-- **The positions and carriers at every corner, with types at the members, from the laws of the turned pair
actions at the members** (Lemmas 15.17 and 15.24). -/
theorem BentCellPremises.cornerPartsMem_of_turnedLawsMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V) (hP : B.PieceTypesMem Mb vsel)
    (hK : B.TurnedLawsMem Mb vsel hP) : B.CornerPartsMem Mb :=
  fun c₀ hc hζ => ⟨_, ⟨B.hostPartsMem Mb vsel hP c₀ hc hζ (hK c₀ hc hζ)⟩⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
