module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentAdjoinFrame
public import SymPlGH.Evaluation.Odd.Record.VacuaReaders
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedMates
public import SymPlGH.Evaluation.Odd.Record.LegsX.FusedBendSys
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The readers of the pieces pass the vacua of a cell at the bend datum (Section 15)

Lemma 15.17 (the projection rule for the actual projections on `F_R(T)`; an opened map is
actual when it is the restriction of an actual `A`-bimodule map), Lemmas 13.19, 13.27, 15.16 and 15.23.

At the member frame placement of the bend datum of the fused datum with the wire of a shore, the readers of the slot
pieces and the genuine dual pieces, their mates (bent through the realized cups and caps) and the readings of the
letters on the words of wire letters are realized; so are the readers and their mates carried to the words of wire
letters. When the projection rule holds on the words of wire letters for the realized maps, the readers pass the vacua
of a lawful cell whose letters are read on those words (`FrobNewCodes.Placement.bendWire_readers`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word PhysicalFrame
open PlanarCounting.Statement (ExactFieldPresentation)

section FrobWirePlacement

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record PhysicalFrame

variable {q : ℕ} {Pr : Presentation q q} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

namespace Placement

variable {N} (Np : N.Placement) {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (finite : C.HasFiniteRawType)
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders) (rd : ∀ j t, R'.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))
  (hδ : (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X E rd)
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h)
  (hX : X.SupportRecord pair) (s : Bool)
  (hwire : ∀ d : Degree period,
    d = ExpansionTable.pairDegV period s ∨ d = -ExpansionTable.pairDegV period s →
    (Np.familyRanges xfer roots C conj keep).LetterCoactionActual
      (N.letterSort (Charged.chargeOf period (Charged.dletter period s d))) (Charged.dletter period s d)
      (S.rd (Charged.chargeOf period (Charged.dletter period s d))).proj)

open scoped RNatCell.Notation.Eb Notation.lawsb Notation.WFPB_2 RNatCell.Notation.Wb_hWb RNatCell.Notation.Fb
  RNatCell.Notation.Ib RNatCell.Notation.lawsg_2

set_option hygiene false in
local notation "WFPG" => Np.bendAdjoinFramePlacement R' xfer roots C conj keep X E s

set_option hygiene false in
local notation "hRPg" => Np.bendAdjoin_rootPieces R' xfer roots C conj keep X E rd hδ hX s hwire

include hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused inputs pass the vacua of a lawful cell
at the datum with the wire** (Lemmas 15.16, 15.17 and 15.23): when the letters are read on words of
wire letters by maps realized at the member frame placement of the bend datum and the projection rule holds on the
words of wire letters for the maps realized there. The readers and their mates are realized, through the realized cups
and caps, and so are their maps carried to the words of wire letters; they are idempotent by the snake identities of
the fused datum. -/
theorem bendAdjoin_readers {Cw : RecordDatum.WireCell (lawsg)} (hC : Cw.Laws)
    (Fl : Cw.vacua.FusedLetters) (hreal : ∀ c, (WFPG).ORealized R'.ι (lawsg) (Fl.φ c))
    (hw : Cw.vacua.ProjRuleOn Fl.wire (fun {_} J => (WFPG).ORealized R'.ι (lawsg) J)) :
    Cw.vacua.Readers (RecordDatum.wireSmReader (Wb) (Ib).laws) :=
  RecordDatum.RecordVacua.readers_wireSmReader_of_projRule (Ib).laws (hWb) (X.fusedBend_snakeSys (Eb).srt (Eb).rs
      (Eb).readerL)
    Fl hw (RecordDatum.WireCell.pass_comp_e hC)
    (fun p => LinePlacement.realized_flatConj (hRPg) R'.iso (fun h => local_adjoint C conj keep h) Fl hreal
      (Np.bendAdjoin_realized_wireSmReader R' xfer roots C conj keep X E rd hδ hX s hwire p))
    (fun p => LinePlacement.realized_flatConj (hRPg) R'.iso (fun h => local_adjoint C conj keep h) Fl hreal
      (LinePlacement.ORealized.mateLetter (hRPg) R'.iso (fun h => local_adjoint C conj keep h) _
        (Np.bendAdjoin_realized_ocup R' xfer roots C conj keep X E rd hδ hX s hwire _)
        (Np.bendAdjoin_realized_ocap R' xfer roots C conj keep X E rd hδ hX s hwire _)
        (Np.bendAdjoin_realized_wireSmReader R' xfer roots C conj keep X E rd hδ hX s hwire p)))

set_option maxHeartbeats 700000 in
include hX hwire rd hδ in
/-- **The readers of the slot pieces and the genuine dual pieces of the fused datum pass the vacua of a lawful cell at
the bend datum** (Lemmas 15.16, 15.17 and 15.23): when the letters are read on words of wire
letters by maps realized at the member frame placement of the bend datum and the projection rule holds on the words
of wire letters for the maps realized there. The readers and their mates are realized, through the realized cups and
caps, and so are their maps carried to the words of wire letters; they are idempotent by the snake identities of the
fused datum. -/
theorem bendWire_readers (laws₀ : (Fb).Laws) {Cw : RecordDatum.WireCell (lawsb)} (hC : Cw.Laws)
    (Fl : Cw.vacua.FusedLetters) (hreal : ∀ c, (WFPB).ORealized R'.ι (lawsb) (Fl.φ c))
    (hw : Cw.vacua.ProjRuleOn Fl.wire (fun {_} J => (WFPB).ORealized R'.ι (lawsb) J)) :
    Cw.vacua.Readers (RecordDatum.wireSmReader (Wb) laws₀) :=
  Np.bendAdjoin_readers R' xfer roots C conj keep X E rd hδ hX s hwire hC Fl hreal hw

end Placement

end FrobNewCodes

end FrobWirePlacement

end SymPlGH.Evaluation.Odd.Record
