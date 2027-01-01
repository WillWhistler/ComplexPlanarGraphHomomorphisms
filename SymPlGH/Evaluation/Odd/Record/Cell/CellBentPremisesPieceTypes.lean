module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.EntryBentHostParts
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The types of the selected pieces of the host of the cell at its cell premises (Lemma 15.17)

See Section 15.

The cell premises of the route at the bend datum built from the data of the host of the cell
(`RNatCell.CellBentData.premises`) carry the vacua, the fused letters and the vacuum selection of the data, so the types
of the selected pieces of the data are those of the premises (`RNatCell.CellBentData.premises_pieceTypes`). The laws
of the turned pair actions and the chosen types of the pieces of the premises, at the types of the data, are
`RNatCell.CellBentData.turnedLawsAt` and `RNatCell.CellBentData.pieceTyAt`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes RecordDatum
open SymPlGH.Even.Record (pointReaders)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite} {N : FrobNewCodes S}
  {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders} (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges Y.xfer Y.roots C Y.conj Y.keep).FusedReadersActual Cd R' X E rd)
  (I : RNatCell.CellBentData Y Np R' X E) (hX : X.SupportRecord pair) (hrdV : I.cw.vacua.Readers I.rdW)
  (hPV : I.cw.vacua.PhysVacua I.pfb) (hcounts : FusedSlotCountsAt I.dB X E)

open scoped Notation.Ib

set_option hygiene false in
local notation "Wb" => WireLetters.toBend (X.fused_dual_dualSys E.srt E.rs E.readerL)
  (X.fusedWireSys E.srt E.rs E.readerL false)

set_option hygiene false in
local notation "Rb" => (Ib).datum.adjoinWire (Wb)

set_option hygiene false in
local notation "PrI" => I.premises rd hδ hX hrdV hPV hcounts

/-- **The types of the selected pieces of the host of the cell are the types of the selected pieces of its cell
premises** (Lemma 15.17): the premises of the route at the bend datum from the data of the host of the cell
carry the vacua, the fused letters and the vacuum selection of the data, so the two statements of the types agree. -/
theorem RNatCell.CellBentData.premises_pieceTypes (h : I.PieceTypes) : (PrI).PieceTypes := by
  kernel_exact @h

/-- **The laws of the turned pair actions at every corner of the cell premises of the host of the cell, at the types
of the selected pieces of its data** (Lemma 15.17). -/
def RNatCell.CellBentData.turnedLawsAt (h : I.PieceTypes) : Prop :=
  (PrI).TurnedLaws (RNatCell.CellBentData.premises_pieceTypes rd hδ I hX hrdV hPV hcounts h)

end SymPlGH.Evaluation.Odd.Record
