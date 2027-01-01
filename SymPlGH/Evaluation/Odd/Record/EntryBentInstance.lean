module

public import SymPlGH.Evaluation.Odd.Record.EntryBentExterior
public import SymPlGH.Evaluation.Odd.Record.EntryBentReaders
public import SymPlGH.Evaluation.Odd.Record.Bent.BentWirePlacement
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderCounts
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerGrams
public import SymPlGH.Evaluation.Odd.Record.Wire.WireLetterDom
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedReaderSlots
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The premises of the route at the bend datum on the slot pieces and their genuine duals

Sections 13 and 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20.

At a record frame of the codes of the verification component, the family of pieces of the corners is that of the slot
pieces and their genuine duals of the fused datum, read in the bend datum with the wire of the shore `false`
(`RecordDatum.wireSmReader`): its readers are idempotent self-adjoint bimodule maps over embedded letters, its slot
pieces are the slot pieces (`RecordDatum.smSlotPiece`), and the mates of its cut readers are cut readers of its dual
pieces. Its readers, the cups, the caps of the wire letters and the readings of the letters on their wire words are
realized physically at the bend frame. The dimension counts of the readers of the slots give the Grams of the cut
readers (`RecordDatum.smReaderGrams_of_counts`, `RecordDatum.wireCutGrams_of_grams`), and every atom of the scalars
lying below the incidence of a whole type gives at each corner a type with the corner below its incidence. Each piece
live at a corner read as `1` has a type when the premises give one (`RNatCell.BentCellPremises.PieceTypes`,
Lemma 15.17): the corner lies below its incidence, and the cut units of its two blocks act as the identity on the
selected piece, the range of the reader of the piece at the corner (`RNatCell.PieceUnitLaws`,
`RNatCell.BentCellPremises.pieceTy`).

So a lawful cell with all slot permutations, fused letters on a host of four wire pairs, vacua passing the readers,
realized physically and every atom of the scalars below an incidence (`RNatCell.BentCellPremises`), with at each
corner the types of the live pieces, carriers of the turned pair actions, a bound and the block densities
(`RNatCell.BentCornerData`), give the premises of the route (`RNatCell.BentCellPremises.bentPremises`), and at every
record frame the complete entries (`rnatEntry_of_bentInputs`).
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
  Notation.baseW Notation.rdW Notation.hbW_hιW Notation.PckU

include Np in
/-- **The cut units of the blocks of a type act as the identity on a selected piece** (Lemma 15.17): on
the range of the reader of the piece `a` at `c₀`, carried to its fused pair word, the cut unit of the block `i` of the
type `t` acts as the identity through the left turned pair action of the host of `t`, and the cut unit of its block
`j` through the right one. -/
def PieceUnitLaws (Cw : WireCell (lawsb)) (Fl : Cw.vacua.FusedLetters) (hH : Cw.host = HW)
    (bp : Cw.vacua.BlockLetterActs dW) (ξ : (Ib).L.K)
    (hfl : ∀ a, Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ Fl.fl (baseW a) = [dW, (Rb).dual dW])
    (c₀ : (Rb).Reg → (Ib).L.K) (a : Fin (Ib).datum.slotMatePieces) (t : Cw.vacua.WT) : Prop :=
  let _ : N.Placement := Np
  PckU ≫ (λ_ _).inv ≫ ((Cw.vacua.rU t.1 ≫ Cw.vacua.rQ t.1 t.2.1) ▷ _) ≫
      RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedLact bp ξ t.1 t.2.1 hH
        (Fl.side dW (base := baseW) a)) =
        PckU ∧
    PckU ≫ (ρ_ _).inv ≫ (_ ◁ (Cw.vacua.rU t.1 ≫ Cw.vacua.rQ t.1 t.2.2.1)) ≫
      RecordDatum.wordRd (lawsb) (Cw.vacua.turnedFusedRact bp ξ t.1 t.2.2.1 hH
        (Fl.side dW (base := baseW) a)) = PckU

open scoped Notation.AtC

include Np in
/-- **The cell premises of the route at the bend datum** (Lemmas 13.28, 15.16 and 15.17, Section 15, Theorem 15.20): a
lawful cell of the bend datum with the wire of the shore `false` with all slot permutations; fused
letters of the cell on a host of four pairs `[V^∨, V]`, lawful passages and actions of its two blocks on the letters
realized physically, a nonzero scale of the contractions, every letter other than the wire letters read on a fused
pair word, the readings of the letters realized at the member frame placement; vacua of the cell with their laws
passing the readers of the slot pieces and their genuine duals, realized physically; every atom of the scalars passing
the embedded letters passing the projection of every vacuum; every such atom below the incidence of a whole type; and
the dimension counts of the readers of the slots with the block dimension of the cell. -/
structure BentCellPremises where
  Cw : WireCell (lawsb)
  hC : Cw.Laws
  hslot : Cw.slotGroup = ⊤
  Fl : Cw.vacua.FusedLetters
  hH : Cw.host = HW
  bp : Cw.vacua.BlockLetterActs dW
  hbp : bp.Obimod
  hbpw : ∀ w, bp.Passes w
  hbp_p : bp.Phys (PFB)
  ξ : (Ib).L.K
  hξ : ξ ≠ 0
  hFl : ∀ c : Fin (Rb).letters,
    ¬ (c = RecordDatum.wire (R := (Ib).datum) ∨ c = RecordDatum.wireDual (R := (Ib).datum)) →
    Fl.fl c = [(Rb).dual dW, dW] ∨ Fl.fl c = [dW, (Rb).dual dW]
  hreal : ∀ c, (WFPB).ORealized R'.ι (lawsb) (Fl.φ c)
  Y : Cw.vacua.Vacua
  hY : Y.Laws
  hrdV : Cw.vacua.Readers (rdW)
  hPV : Cw.vacua.PhysVacua (PFB)
  hcV : ∀ c₀ : (Rb).Reg → (Ib).L.K,
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c₀ →
      ∀ v, ocut (Rb) c₀ (Cw.vacua.e v) = rcut (lawsb) c₀ (Cw.vacua.e v)
  below : ∀ {c : (Rb).Reg → (Ib).L.K},
    ((WireCell.lifts Cw).scalarLetterAlgebra (WireCell.lifts_laws hC) (Set.range wemb)).IsAtom c →
      ∃ t, (Rb).prod c ((WireCell.lifts Cw).inc t) = c
  hcounts : FusedSlotCountsAt Cw.dB X E
  /-- The vacuum of each piece at each atom. -/
  vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → Cw.vacua.V

variable {cell Np R' X E}

include Np in
/-- **The letters of the pieces are read on fused pair words.** -/
theorem BentCellPremises.hfl (B : BentCellPremises cell Np R' X E) (a : Fin (Ib).datum.slotMatePieces) :
    B.Fl.fl (baseW a) = [(Rb).dual dW, dW] ∨ B.Fl.fl (baseW a) = [dW, (Rb).dual dW] :=
  B.hFl _ (not_wire_wemb _)

include Np in
/-- **A type at an atom with the atom below its incidence** (Section 15). -/
def BentCellPremises.cornerType (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) :
    B.Cw.vacua.WT :=
  Classical.choose (B.below hc)

include Np in
/-- An atom below `c₀` absorbs the inclusion of the corner type. -/
theorem BentCellPremises.prod_inc_cornerType (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) :
    (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) = c₀ :=
  Classical.choose_spec (B.below hc)

include Np in
/-- **The incidence of the corner type passes every letter.** -/
theorem BentCellPremises.cornerInc_letterCentral (B : BentCellPremises cell Np R' X E)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) :
    (Rb).LetterCentral (lawsb) (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) :=
  ⟨((WireCell.lifts_laws B.hC).inc_central _).1, fun b _ => (WireCell.lifts_laws B.hC).inc_letter _ b⟩

include Np in
/-- **The incidence of the corner type is idempotent.** -/
theorem BentCellPremises.cornerInc_idem (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) :
    (Rb).prod (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) =
      B.Cw.vacua.wholeLifts.inc (B.cornerType hc) :=
  ((WireCell.lifts_laws B.hC).inc_central _).2.2

include Np in
/-- **The corner lies below the incidence of the corner type**, the incidence on the left. -/
theorem BentCellPremises.cornerInc_prod (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) :
    (Rb).prod (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) c₀ = c₀ :=
  (prod_comm_of_central (B.cornerInc_letterCentral hc).1 c₀).trans (B.prod_inc_cornerType hc)

include Np in
/-- **The types of the selected pieces at every corner** (Lemma 15.17): at every atom of the scalars passing
the embedded letters read as `1` and every piece live there, a whole type with the atom below its incidence whose cut
units act as the identity on the selected piece. -/
def BentCellPremises.PieceTypes (B : BentCellPremises cell Np R' X E) : Prop :=
  ∀ {c₀ : (Rb).Reg → (Ib).L.K},
    ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀ →
      ∑ i, (Rb).reading i * c₀ i = 1 → ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → ∃ t : B.Cw.vacua.WT, t.1 = B.vsel c₀ a ∧
        (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc t) = c₀ ∧ PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl c₀ a t

include Np in
/-- **A type of every piece at a corner, at the vacuum of the piece**: at a live piece a type at
the vacuum of the piece, with the corner below its incidence and its cut units acting as the identity on the piece. -/
theorem BentCellPremises.exists_pieceTy_vsel (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (a : Fin (Ib).datum.slotMatePieces) :
    ∃ t : B.Cw.vacua.WT, ocut (Rb) c₀ (rdW a) ≠ 0 → t.1 = B.vsel c₀ a ∧
      (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc t) = c₀ ∧
        PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl c₀ a t := by
  by_cases ha : ocut (Rb) c₀ (rdW a) = 0
  · exact ⟨B.cornerType hc, fun h => absurd ha h⟩
  · obtain ⟨t, ht⟩ := hP hc hζ a ha
    exact ⟨t, fun _ => ht⟩

include Np in
/-- **The type of a piece at a corner** (Lemma 15.17), at the vacuum of the piece. -/
def BentCellPremises.pieceTy (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (a : Fin (Ib).datum.slotMatePieces) : B.Cw.vacua.WT :=
  Classical.choose (B.exists_pieceTy_vsel hP hc hζ a)

include Np in
/-- The specification of the piece types at an atom below a corner. -/
theorem BentCellPremises.pieceTy_spec (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) {a : Fin (Ib).datum.slotMatePieces} (ha : ocut (Rb) c₀ (rdW a) ≠ 0) :
    (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (B.pieceTy hP hc hζ a)) = c₀ ∧
      PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl c₀ a (B.pieceTy hP hc hζ a) :=
  (Classical.choose_spec (B.exists_pieceTy_vsel hP hc hζ a) ha).2

include Np in
/-- **The type of a live piece sits at the vacuum of the piece**. -/
theorem BentCellPremises.pieceTy_fst (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) {a : Fin (Ib).datum.slotMatePieces} (ha : ocut (Rb) c₀ (rdW a) ≠ 0) :
    (B.pieceTy hP hc hζ a).1 = B.vsel c₀ a :=
  (Classical.choose_spec (B.exists_pieceTy_vsel hP hc hζ a) ha).1

include Np in
/-- **The corner lies below the incidence of the type of every live piece.** -/
theorem BentCellPremises.prod_inc_pieceTy (B : BentCellPremises cell Np R' X E) (hP : B.PieceTypes)
    {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (a : Fin (Ib).datum.slotMatePieces) (ha : ocut (Rb) c₀ (rdW a) ≠ 0) :
    (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (B.pieceTy hP hc hζ a)) = c₀ :=
  (B.pieceTy_spec hP hc hζ ha).1

set_option hygiene false in
local notation "tyC" => B.Cw.vacua.cornerTy (rdW) c₀ tyN (B.cornerType hc)

set_option hygiene false in
local notation "EXW" => FrobNewCodes.Placement.bentExterior R' X E B.Fl B.hH B.bp B.ξ (rdW) B.hfl c₀ tyN
  (B.cornerType hc)

open scoped Notation.Pf Notation.κf

set_option hygiene false in
local notation "SCh" => slotCharts Np R' X E (Ib).datum.smSlotPiece (hbW) (hιW) c₀ ((EXW).cut c₀).charts

set_option maxHeartbeats 2400000 in
include Np in
/-- **The corner data of the route at the bend datum** (Section 15, Lemmas 15.16 and 15.17, Theorem 15.20): at an
atom `c₀` of the scalars passing the embedded letters, the types of the pieces live at `c₀` with `c₀` below their
incidences; central idempotent positions passing every letter, below the incidence of the corner type and summing to
it, with carriers of the fused
pair words of the live pieces on which the host reads the turned pair actions of their types, the cut reader carried
to the pair a carrier map; a bound and the block densities at the atoms below `c₀`. -/
structure BentCornerData (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) (c₀ : (Rb).Reg → (Ib).L.K)
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀) where
  tyN : Fin (Ib).datum.slotMatePieces → B.Cw.vacua.WT
  hlive : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 → (Rb).prod c₀ (B.Cw.vacua.wholeLifts.inc (tyN a)) = c₀
  np : ℕ
  z : Fin np → (Rb).Reg → (Ib).L.K
  hzl : ∀ c, (Rb).LetterCentral (lawsb) (z c)
  hzz : ∀ c, (Rb).prod (z c) (z c) = z c
  hsum : ∑ c, z c = B.Cw.vacua.wholeLifts.inc (B.cornerType hc)
  hzw : ∀ c, (Rb).prod (z c) (B.Cw.vacua.wholeLifts.inc (B.cornerType hc)) = z c
  K : Fin np → ∀ a, PairCarrier (Pf a)
  ρL : ∀ c a, B.Cw.vacua.rH (tyC a).1 ⟶ (K c a).BL
  ρR : ∀ c a, B.Cw.vacua.rH (tyC a).1 ⟶ (K c a).BR
  hcar : ∀ a, ocut (Rb) c₀ (rdW a) ≠ 0 →
    (∀ c, (K c a).LawsAt (κf c)) ∧
    (∀ c, (K c a).Reads (κf c)
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyC a).1 (tyC a).2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyC a).1 (tyC a).2.2.1 B.hH
        (B.Fl.side dW (base := baseW) a)))
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyC a).1 (tyC a).2.1)
      (RecordDatum.RecordVacua.ExteriorActions.rMop B.Cw.vacua (tyC a).1 (tyC a).2.2.1)
      (B.Cw.vacua.rU (tyC a).1 ≫ B.Cw.vacua.rQ (tyC a).1 (tyC a).2.1)
      (B.Cw.vacua.rU (tyC a).1 ≫ B.Cw.vacua.rQ (tyC a).1 (tyC a).2.2.1)
      (B.Cw.vacua.rQ (tyC a).1 (tyC a).2.1) (B.Cw.vacua.rQ (tyC a).1 (tyC a).2.2.1) (ρL c a) (ρR c a)) ∧
    ∀ c, (K c a).ReaderMap (κf c)
      (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (B.Fl.pieceφ dW B.hfl a)) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫
          RecordDatum.wordRd (lawsb) (B.Fl.pieceφ dW B.hfl a))
  bound : ℕ
  hden : ∀ (par : Fin (Ib).datum.slotPieces → ℕ → ZMod 2)
    (ρT : ∀ e : (WireCell.lifts B.Cw).Atom, (WireCell.lifts B.Cw).AtomReading (SCh).ty
      ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) par e)
    (hρT : ∀ e : (WireCell.lifts B.Cw).Atom, (Rb).prod e.1 c₀ = e.1 → (ρT e).Laws)
    (T : (WireCell.lifts B.Cw).StoredTable (CLB)
      (LegGens.sup (WholeLifts.LiftGen B.Cw.vacua.wholeLifts (EXW).toLocalActions.charts (qB))
        (B.Cw.vacua.VacGen (qB)))
      (SCh) ((WireCell.lifts B.Cw).dim ∘ (SCh).ty) (fun _ => par) ρT bound fun e => (Rb).prod e.1 c₀ = e.1)
    (e : (WireCell.lifts B.Cw).Atom) (he : (Rb).prod e.1 c₀ = e.1),
    AtomDensityData (wireTableShared (Ib) (Wb) (hWb) (WireCell.lifts_laws B.hC) par hρT T) (SCh) c₀
      (WireCell.lifts_laws B.hC)
      ((WireCell.lifts B.Cw).split (WireCell.lifts_laws B.hC) fun a h => (wire_atom_split (Ib) (Wb) (hWb) hatoms a h).1)
      e he (ρT e) (hρT e he) (T.genDataAt e) (wembLetterDom (Wb) (Ib).laws) (T.AtBlock e)

include Np in
/-- **The Grams of the readers of the slot pieces and their genuine duals** (Section 15): from
the dimension counts of the readers of the slots, on a nonempty frame. -/
theorem BentCellPremises.exists_grams (B : BentCellPremises cell Np R' X E) (hk : 0 < k')
    (a : Fin (Ib).datum.slotMatePieces) :
    ∃ P Q : (Ib).datum.Reg → X.L.K, (Ib).datum.IsCentralIdem P ∧ (Ib).datum.IsCentralIdem Q ∧
      (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
        (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) a)) = (B.Cw.dB : X.L.K) • P ∧
      (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
        (oadj (Ib).laws (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) a))) = (B.Cw.dB : X.L.K) • Q :=
  RecordDatum.smReaderGrams_of_counts (Ib).laws (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
    (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
      (Eb).readerL)
    ((Eb).readerCount_pos hk) (B.Cw.dB : X.L.K) (fun b i => (B.hcounts b i).1)
    (fun b i => (B.hcounts b i).2) a

include Np in
/-- The left Gram projection of a piece. -/
def BentCellPremises.gramP (B : BentCellPremises cell Np R' X E) (hk : 0 < k')
    (a : Fin (Ib).datum.slotMatePieces) : (Ib).datum.Reg → X.L.K :=
  Classical.choose (B.exists_grams hk a)

include Np in
/-- The right Gram projection of a piece. -/
def BentCellPremises.gramQ (B : BentCellPremises cell Np R' X E) (hk : 0 < k')
    (a : Fin (Ib).datum.slotMatePieces) : (Ib).datum.Reg → X.L.K :=
  Classical.choose (Classical.choose_spec (B.exists_grams hk a))

include Np in
/-- The Gram value of a slot mate piece at the bent datum. -/
theorem BentCellPremises.gram_spec (B : BentCellPremises cell Np R' X E) (hk : 0 < k')
    (a : Fin (Ib).datum.slotMatePieces) :
    (Ib).datum.IsCentralIdem (B.gramP hk a) ∧ (Ib).datum.IsCentralIdem (B.gramQ hk a) ∧
      (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
        (pieceCup (Ib).laws ((Ib).datum.smReader (Ib).laws) a)) = (B.Cw.dB : X.L.K) • B.gramP hk a ∧
      (Ib).datum.gramValue (atUnit ((Ib).datum.regAlgebra (Ib).laws)
        (oadj (Ib).laws (pieceCap (Ib).laws ((Ib).datum.smReader (Ib).laws) a))) =
        (B.Cw.dB : X.L.K) • B.gramQ hk a :=
  Classical.choose_spec (Classical.choose_spec (B.exists_grams hk a))

set_option maxHeartbeats 480000 in
include Np in
/-- **The premises of the corner inputs at a corner** (Lemmas 13.28, 15.16 and 15.17, Section 15, Theorem 15.20):
the slot pieces and their genuine duals with their mates (`exists_mate_cutWireSmReaders`), the exterior actions of the
turned pair actions of the host (`BentCornerPremises.ofBentExterior`), their cut laws from the carriers
(`bentExterior_cut_laws`), the physical realizations of the caps, the readings, the cups and the readers at the bend
frame, and the Grams of the cut readers from the dimension counts (`wireCutGrams_of_grams`). -/
def BentCellPremises.cornerPremises (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) {c₀ : (Rb).Reg → (Ib).L.K}
    (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀)
    (Dc : BentCornerData hatoms B c₀ hc) :
    BentCornerPremises cell Np R' X E B.Cw B.hC (wire_atom_split (Ib) (Wb) (hWb) hatoms) c₀ :=
  have hk : 0 < k' := ComplexRecordData.rdim_pos_of_minimalAvailableProj hav
  have hwire := Np.wireCoactionActual cell.xfer cell.roots C cell.conj cell.keep finite false
  have hrdb : ∀ a, (Rb).OBimod (lawsb) (rdW a) := fun a => obimod_wireSmReader (Ib).laws (hWb) a
  have hri : ∀ a, ocomp (lawsb) (rdW a) (rdW a) = rdW a := fun a =>
    wireSmReader_idem (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL) a
  have hG := wireCutGrams_of_grams (Wb) (hWb) (fun a => (Ib).datum.obimod_smReader (Ib).laws a) hc.1.1.1 hc.2.1
    hc.2.2.1 (fun a => hc.1.1.2 _ ⟨_, rfl⟩) (fun _ => (B.Cw.dB : X.L.K)) (fun a => (B.gram_spec hk a).1)
    (fun a => (B.gram_spec hk a).2.1) (fun a => (B.gram_spec hk a).2.2.1) (fun a => (B.gram_spec hk a).2.2.2)
  BentCornerPremises.ofBentExterior cell Np R' X E rd hδ B.hC hav hsupp (rdW) hrdb hri
    (fun a => wireSmReader_adj (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) a)
    (fun a => ⟨_, rfl⟩) (Ib).datum.smSlotPiece (hbW) (hιW)
    (fun k _ a => exists_mate_cutWireSmReaders (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs (Eb).readerL)
      (X.fusedBend_standardBendsSys (Eb).srt (Eb).rs (Eb).readerL) (X.fusedBend_pivotalBends'Sys (Eb).srt (Eb).rs
        (Eb).readerL)
      ((Eb).readerCount_pos hk) hc.1.1 k.1 a)
    B.Y B.hY B.hrdV (B.hcV c₀ hc) B.hPV B.Fl B.hH B.bp B.ξ B.hξ B.hfl Dc.tyN (B.cornerType hc) Dc.hlive
    (B.prod_inc_cornerType hc)
    (FrobNewCodes.Placement.bentExterior_cut_laws B.hC B.hbp B.hbpw hc.1.1.1 (B.hcV c₀ hc) hc.2.2.1 hrdb hri B.hrdV
      (RecordDatum.RecordVacua.prod_inc_cornerTy Dc.hlive (B.prod_inc_cornerType hc)) Dc.hzl Dc.hzz
      (B.cornerInc_letterCentral hc) (B.cornerInc_idem hc) Dc.hsum Dc.hzw (B.cornerInc_prod hc) Dc.K
      Dc.ρL Dc.ρR Dc.hcar)
    (Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _)
    (Np.ophys_ocap_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false hwire _)
    (fun c => Np.ophys_of_oRealized_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
      false hwire (B.Fl.obimod_φ c) (B.hreal c)) B.hbp_p
    (fun a => Np.ophys_ocup_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp false
      hwire _)
    (fun a => Np.ophys_wireSmReader_bendAdjoin R' cell.xfer cell.roots C cell.conj cell.keep finite X E rd hδ hav hsupp
      false hwire a)
    hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2 Dc.bound Dc.hden

/-- **The corner data at every corner** read as `1`. -/
def BentCellPremises.Corners (hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a)
    (B : BentCellPremises cell Np R' X E) : Prop :=
  ∀ c₀ (hc : ((WireCell.lifts B.Cw).scalarLetterAlgebra (WireCell.lifts_laws B.hC) (Set.range wemb)).IsAtom c₀),
    ∑ i, (Rb).reading i * c₀ i = 1 → Nonempty (BentCornerData hatoms B c₀ hc)

/-- **The premises of the route at the bend datum** (Section 15, Lemmas 15.16, 15.17 and 15.24): the
cell premises with the
corner data at every atom of the scalars passing the embedded letters read as `1`. -/
def BentCellPremises.bentPremises (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
      ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
    (hsupp : X.SupportRecord pair) {hatoms : ∀ a, (Ib).datum.IsAtomIdem a → (Ib).datum.MinimalCentral a}
    (B : BentCellPremises cell Np R' X E) (hB : B.Corners hatoms) : BentPremises cell Np R' X E hatoms :=
  ⟨⟨0, Nat.two_pos⟩, B.Cw, B.hC, B.hslot, fun c₀ hc hζ => B.cornerPremises rd hδ hav hsupp hc (hB c₀ hc hζ).some⟩

end RNatCell

end Bent

/-- **The cell premises and the corner data at every record frame of the codes of the verification component**
(Section 15, Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20): at every record frame with the readers of the
points of
`J`, the frame chain, the opening, the resolution and the entries of the code of the centre over the field of
the record, at its minimal available root and support record,
cell premises at the bend datum with the wire of the shore
`false`, with corner data at every atom of the scalars passing the embedded letters read as `1`. -/
def RNatBentInputs : Prop :=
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
          (hR : MatOverL X.L R'.ι) (hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
          (hatoms : ∀ a, (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.IsAtomIdem a →
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.MinimalCentral a),
          ComplexRecordData.MinimalAvailableProj (C := X.complexData)
            ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h →
          X.SupportRecord pair →
          ∃ B : RNatCell.BentCellPremises cell Np R' X E, B.Corners hatoms

/-- **The complete entries from the cell premises and the corner data** (Section 15,
Lemmas 15.16, 15.17, 15.19 and 15.24, Theorem 15.20): `RNatBentInputs` gives `RNatEntry`. -/
theorem rnatEntry_of_bentInputs (h : RNatBentInputs) : RNatEntry := by
  refine rnatEntry_of_bentPremises ?_
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E rd hδ hown hrank hK hO hR hE hatoms hav hsupp
  obtain ⟨B, hB⟩ := h C hs finite roots pair S cell N Np hN R' X E rd hδ hown hrank hK hO hR hE hatoms hav hsupp
  exact ⟨B.bentPremises rd hδ hav hsupp hB⟩

end SymPlGH.Evaluation.Odd.Record
