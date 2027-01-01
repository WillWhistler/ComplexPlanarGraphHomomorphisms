module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPiecePositionsOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCellCopies
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellOrbit
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyDichotomy

public import SymPlGH.Evaluation.Odd.Record.Bent.BentPieceOwnBlock
public import SymPlGH.Util.KernelTerms
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The block of each selected piece from the parts at its copies (Lemma 15.17)

Lemma 15.17 (the copy unit of `(i, j)` acts on the pair as the projection onto `Y_(ij)`; the transported index
is used at the far end of a passage; the diagonal is read at the common reference).

At an atom and a live piece, let the cut unit of one block of the chosen vacuum be a copy lying in the block, passing
the letters of the fused pair words and on the projection of the vacuum, with a copy form `∑_h C_h (B_h ⊗ 1)`, and let
the chart of the selected piece be a sum of parts on which the columns select points `s x`, with the maps at the
selected points fixing every part (`RNatCell.CopyFixPart`); and likewise for one block through the right action. Then
the piece lies in its own block on either side (`RNatCell.pieceOwnBlock_of_parts`). At the host of the cell the copies
of the centre at the positions are such copies (`CellBentData.copyAt_facts`), so the copy forms and the parts give the
block of each piece (`RNatCell.CellBentData.OwnParts`, `RNatCell.CellBentData.pieceOwnBlock_of_parts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Pieces

open RecordDatum RecordDatum.WholeLifts

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.HW Notation.baseW Notation.rdW Notation.PckU Notation.AtC

end RNatCell

end Pieces

open SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.OrderedCoordinateMatrix

/-! ### The host of the cell -/

section HostData

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell

variable (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement) {Cd : N.family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib_2 Notation.Rb_4 Notation.lawsb_5 Notation.wW_baseW Notation.dW_4 Notation.hflI
  Notation.hflW_2

set_option hygiene false in
local notation "rdW" => RecordDatum.wireSmReader (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (Eb).srt (Eb).rs
  (Eb).readerL) (X.fusedWireSys (Eb).srt (Eb).rs (Eb).readerL false)) (Ib).laws

set_option hygiene false in
local notation "PckI" => (RecordDatum.wordRd (lawsb) (RecordDatum.oadj (lawsb) (I.fl.pieceφ dW hflW a)) ≫
  RecordDatum.wordRd (lawsb) (RecordDatum.ocut (Rb) c₀ (rdW a)) ≫ RecordDatum.wordRd (lawsb) (I.fl.pieceφ dW hflW a))

open scoped Notation.AtI_2

variable {Y Np R' X E}

end RNatCell

end HostData

end SymPlGH.Evaluation.Odd.Record
