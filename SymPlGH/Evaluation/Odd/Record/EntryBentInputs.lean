module

public import SymPlGH.Evaluation.Odd.Record.EntryBentInstance
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The corner data at the bend datum from the piece types, the carriers and the densities

Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20.

At an atom `c₀` of the scalars passing the embedded letters, the pieces have types with every live piece below its
incidence (Lemma 15.17). So the corner data of the route (`RNatCell.BentCornerData`) consist of these types,
central idempotent positions below the incidence of the corner type and summing to it, with carriers of the fused
pair words of the pieces on which the host of the type of each piece reads its turned pair actions
(`RNatCell.BentCornerParts`), and a bound with the block densities at the atoms below `c₀`
(`RNatCell.BentCornerDensities`) (`RNatCell.BentCornerData.ofParts`).

At every record frame of the codes of the verification component, cell premises with the positions and carriers at
every corner read as `1` (`RNatBentCells`), and the block densities at every such corner of all cell premises
(`RNatBentDensities`), give the cell premises with the corner data at every corner (`rnatBentInputs_of`).
-/

@[expose] public section


noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts

namespace RecordDatum.RecordVacua

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end RecordDatum.RecordVacua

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

open scoped Notation.tyK_2

set_option hygiene false in
local notation "EXK" => FrobNewCodes.Placement.bentExterior R' X E B.Fl B.hH B.bp B.ξ (rdW) B.hfl c₀ tyN
  (B.cornerType hc)

open scoped Notation.Pf Notation.κf

set_option hygiene false in
local notation "SCh" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) c₀ ((EXK).cut c₀).charts

set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 400000
include Np in
/-- **The positions and carriers at a corner** (Section 15 and Lemma 15.17): at an atom `c₀` of the scalars passing
the embedded letters, with types `tyN` of the pieces, every live piece with `c₀` below the incidence of its type,
central idempotent positions passing every letter, below the incidence of the corner type and summing to it, with
carriers of the fused pair words of the pieces on which the host of the type of each piece reads its turned pair
actions, the cut reader carried to the pair a carrier map. -/
structure BentCornerParts (B : BentCellPremises cell Np R' X E) (c₀ : (Rb).Reg → (Ib).L.K)
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) where
  hlive : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (tyN a)) = c₀
  np : ℕ
  z : Fin np → (Rb).Reg → (Ib).L.K
  hzl : ∀ c, (Rb).LetterCentral (lawsb) (z c)
  hzz : ∀ c, (Rb).prod (z c) (z c) = z c
  hsum : ∑ c, z c = B.Cw.vacua.wholeLifts.inc (B.cornerType hc)
  hzw : ∀ c, (Rb).prod (z c) (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) = z c
  K : Fin np → ∀ a, PairCarrier (Pf a)
  ρL : ∀ c a, B.Cw.vacua.rH (tyK a).1 ⟶ (K c a).BL
  ρR : ∀ c a, B.Cw.vacua.rH (tyK a).1 ⟶ (K c a).BR
  hcar : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
    (∀ c, (K c a).LawsAt (κf c)) ∧
    (∀ c, (K c a).Reads (κf c)
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyK a).1 (tyK a).2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyK a).1 (tyK a).2.2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyK a).1 (tyK a).2.1)
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyK a).1 (tyK a).2.2.1)
      (B.Cw.vacua.rU (tyK a).1 ≫ B.Cw.vacua.rQ (tyK a).1 (tyK a).2.1)
      (B.Cw.vacua.rU (tyK a).1 ≫ B.Cw.vacua.rQ (tyK a).1 (tyK a).2.2.1)
      (B.Cw.vacua.rQ (tyK a).1 (tyK a).2.1) (B.Cw.vacua.rQ (tyK a).1 (tyK a).2.2.1) (ρL c a) (ρR c a)) ∧
    ∀ c, (K c a).ReaderMap (κf c)
      (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))
set_option genInjectivity true
set_option genSizeOfSpec true
set_option maxHeartbeats 200000

set_option genInjectivity false
set_option genSizeOfSpec false
set_option maxHeartbeats 400000
include Np in
/-- **The block densities at a corner** (Theorem 15.20 and Lemma 15.24): at an atom `c₀` of the
scalars passing the embedded letters, every piece at its type `tyN`, a bound and,
for every parity, lawful readings at the atoms below `c₀` and table of stored blocks over them with that bound, the
block densities at the atoms below `c₀`. -/
structure BentCornerDensities (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) (c₀ : (Rb).Reg → (Ib).L.K)
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT) where
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCh).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) par e)
    (hρT : ∀ e : (WireCell.lifts B.Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts B.Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXK).toLocalActions.charts (qB))
        (B.Cw.vacua.VacGen (qB)))
      (SCh) ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) (fun _ => par) ρT bound fun e => (Rb).prod e.1 c₀ = e.1)
    (e : (WireCell.lifts B.Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) (SCh) c₀
      (WireCell.lifts_laws B.hC)
      ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC) fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1)
      e he (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)
set_option genInjectivity true
set_option genSizeOfSpec true
set_option maxHeartbeats 200000

/-- **The corner data from the positions, the carriers and the densities** (Section 15, Lemma 15.17 and Theorem 15.20):
every
live piece takes its type in the positions and carriers, whose incidence lies above the corner. -/
def BentCornerData.ofParts {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    {B : BentCellPremises cell Np R' X E} {c₀ : (Rb).Reg → (Ib).L.K}
    {hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀}
    {tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT}
    (Pt : BentCornerParts B c₀ hc tyN) (Dn : BentCornerDensities hatoms B c₀ hc tyN) :
    BentCornerData hatoms B c₀ hc where
  tyN := tyN
  hlive := Pt.hlive
  np := Pt.np
  z := Pt.z
  hzl := Pt.hzl
  hzz := Pt.hzz
  hsum := Pt.hsum
  hzw := Pt.hzw
  K := Pt.K
  ρL := Pt.ρL
  ρR := Pt.ρR
  hcar := Pt.hcar
  bound := Dn.bound
  hden := Dn.hden

/-- **The positions and carriers at every corner** read as `1`. -/
def BentCellPremises.CornerParts (B : BentCellPremises cell Np R' X E) : Prop :=
  ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀),
    ∑ i, (Rb).reading i * c₀ i = 1 → ∃ tyN, Nonempty (BentCornerParts B c₀ hc tyN)

/-- **The block densities at every corner** read as `1` with positions and carriers. -/
def BentCellPremises.CornerDensities (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) : Prop :=
  ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀),
    ∑ i, (Rb).reading i * c₀ i = 1 → ∀ tyN, BentCornerParts B c₀ hc tyN →
      Nonempty (BentCornerDensities hatoms B c₀ hc tyN)

/-- **The corner data at every corner from the positions, the carriers and the densities.** -/
theorem BentCellPremises.corners_of {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) (hP : B.CornerParts) (hD : B.CornerDensities hatoms) :
    B.Corners hatoms :=
  fun c₀ hc hζ => by
    obtain ⟨tyN, ⟨Pt⟩⟩ := hP c₀ hc hζ
    obtain ⟨Dn⟩ := hD c₀ hc hζ tyN Pt
    exact ⟨BentCornerData.ofParts Pt Dn⟩

end RNatCell

end Bent

/-- **The cell premises with the positions and carriers at every corner** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24): at every record frame with the readers of the action of `J`,
the frame chain, the opening, the
resolution and the entries of the code of the centre over the field of the record, at its minimal available root and
support record, cell premises at the bend datum with the wire of the shore `false`, with positions and carriers at
every
atom of the scalars passing the embedded letters read as `1`, whose vacua satisfy the projection rule on the wire
letters for the maps realized at the bend frame (Section 15). -/
def RNatBentCells : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
          (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X E rd)
          (hown : cell.OwnReadersAt Np R' X E)
          (_hrank : ∀ (t : N.τ) (j : Fin 2), HEq t (RNatSort.comp j) → Cd.rank (Sum.inr t) ≠ 0)
          (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
          (hO : MatOverL X.L cell.O.res.ι)
          (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range),
          ComplexRecordData.MinimalAvailableProj (C := X.complexData)
            ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
          X.SupportRecord pair →
          ∃ B : RNatCell.BentCellPremises cell Np R' X E, B.CornerParts ∧
            B.Cw.vacua.ProjRuleOn B.Fl.wire (fun {_} f =>
              (Np.bendAdjoinFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X E false).ORealized R'.ι
                (adjoinWire_laws (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws
                  (RecordDatum.WireLetters.Laws.toBend
                    (X.fused_dual_dualSys E.srt E.rs E.readerL)
                    (X.fusedWire_lawsSys E.srt E.rs E.readerL false))) f)

end SymPlGH.Evaluation.Odd.Record
