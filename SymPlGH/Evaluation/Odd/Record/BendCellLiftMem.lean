module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetters
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentMem
public import SymPlGH.Evaluation.Odd.Record.Wire.WireReaderCoaction
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRegroup
public import SymPlGH.Evaluation.Odd.Record.ExchangeCopyMem
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The lift of the bend cell is a member of the frame with the pairs (Section 15)

Lemma 15.17 (`A` is presented by all the old slots, one old pair for every factor that is a
bundle, with `K′` the product of the old slots), Lemma 13.19 and Section 15.

At the placement of the new codes of the cell (`cellPlacement`), the lift `(i ⊗ 1) G (i ⊗ 1)ᴴ` of a member `G` of the
frame code beside the record word of a word `V` is a member of the opened frame data of the base letters
(`CodeRanges.adjoinedLift_mem` at the extended family placed by ranges and the base frame data):

* `bank_wireKept_opened`: the opened word of the letters of charge `±1` of a list of the letters of the cell is the
  opening of its base word, a member read on the coordinates `chargedListEquiv` (`hNew`);
* `bank_wireLetters`: the word of a list of the letters of the cell at the member frame placement of the datum with
  the wire is the palette word of its base word, a member read on the coordinates `wireEquiv` (`heu`);
* `bendCell_lift_mem_record`: the membership of the lift on the coordinates of the record word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY_2 Notation.BBY Notation.LObjY Notation.AlphY Notation.CTY
  Notation.CBaseY Notation.ExtCY_2 Notation.RngY Notation.EDagCY Notation.LiftsY_2 Notation.jCY Notation.DbY
  Notation.K_Pab Notation.Wab Notation.cExtY_cLiftY_etc


section Kept

open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)

/-- **The opened word of the letters of charge `±1` of a list of the letters of the cell is the opening of its base
word** (Section 15): the identity read on the coordinates of the letters is a member from the opened kept chart
to the opened chart of the base word. -/
theorem bank_wireKept_opened (l : List Bool) {w : Word (ShoreCharged ⊕ Bool)}
    (hw : chargedListWord Bool (l.map Record.wireLetter) = w) :
    ofEquiv ((Equiv.refl (oneSlotPt S)).prodCongr
        ((chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period)
          (l.map Record.wireLetter)).trans
          (Equiv.cast (congrArg (Fine.wordTy (YB)) hw)))) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (shores (openedKeptWord D period (wireKept period l))) (shores (openedWord D period ((DbY).palWord w)))
        (currents (openedKeptWord D period (wireKept period l))) (currents (openedWord D period ((DbY).palWord w)))
        (openedKeptChart S (wireKept period l)) (openedChart S ((DbY).palWord w) ((DbY).palWordChart w)) := by
  subst hw
  have hw' := shoreCharged_wire_words Y.M (mirrorR1 Y.M) (mirrorRv Y.M) l
  have h := bank_recastWords
    (congrArg (openedWord D period) (palWord_chargedListWord (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
      (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) Y.xfer C Y.positive Y.conj Y.keep Y.roots
      (l.map Record.wireLetter) hw'))
    rfl ((Equiv.refl (oneSlotPt S)).prodCongr
      (chargedListEquiv (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) (l.map Record.wireLetter)))
    (Equiv.refl _)
    (openedChart_recast S (palWord_chargedListWord (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
      (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) Y.xfer C Y.positive Y.conj Y.keep Y.roots
      (l.map Record.wireLetter) hw') _
      (palWordChart_chargedList (shoreCharged Y.M (mirrorR1 Y.M) (mirrorRv Y.M))
        (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)) (shoreDLetter period) Y.xfer C Y.positive Y.conj Y.keep Y.roots
        (l.map Record.wireLetter) hw'))
    rfl (opened_wire (S := S) Y.xfer ((DbY).palWordChart_wire (chargedListWord Bool (l.map Record.wireLetter))))
  convert h using 2 <;> rfl

end Kept


section Letters

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Cr : CodeRanges D period N.family N.V' N.W')
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (Cr.amb t)) (shores (Cr.amb t)) (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t)
    (Cr.ambChart t))
  (ew : CodeRanges.EmptyWire D period) (positive : 0 < q)

set_option hygiene false in
local notation "WFPL" => Cr.adjoinWireFramePlacement full ew Cd R' X E false C positive

/-- **The word of a list of the letters of the cell at the member frame placement of the datum with the wire is the
palette word of its base word** (Lemmas 15.17 and 17.24): the identity read on the coordinates `wireEquiv` of the
record word is a member from the chart of the word at the placement to the palette chart of the base word. -/
theorem bank_wireLetters (l : List Bool) :
    ofEquiv (wireEquiv Y N R' X E l) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores ((WFPL).wordW (l.map (X.cellWireLetter R' E)))) ((DbY).palShores (wireBase Y l))
      (currents ((WFPL).wordW (l.map (X.cellWireLetter R' E)))) ((DbY).palCurrents (wireBase Y l))
      ((WFPL).wordCh (l.map (X.cellWireLetter R' E))) ((DbY).palChart (wireBase Y l)) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_recastCuts
    ((DbY).pal_wire (wireBase Y l)) (len_wireLetters Y N R' X E Cr full ew positive l) rfl
    (palShores_wireLetters Y N R' X E Cr full ew positive l) rfl
    (palCurrents_wireLetters Y N R' X E Cr full ew positive l) rfl (wireEquiv Y N R' X E l) (Equiv.refl _)
    (palChart_wireLetters Y N R' X E Cr full ew positive l) rfl
  convert h using 2 <;> rfl

end Letters


section Cell

open SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))

open scoped Notation.NY_2

set_option hygiene false in
local notation "CrY" => (cellPlacement Y (cellCodes Y fun t => (sc t).leftCode hper) L).familyRanges Y.xfer Y.roots
  C Y.conj Y.keep

set_option hygiene false in
local notation "fullY" => (cellPlacement Y (cellCodes Y fun t => (sc t).leftCode hper) L).familyRanges_full Y.xfer
  Y.roots C Y.conj Y.keep

open scoped Notation.ewY

set_option hygiene false in
local notation "WFPY" => (CrY).adjoinWireFramePlacement (fullY) (ewY) Cd R' X E false C Y.positive

set_option hygiene false in
local notation "JY" => (Σ t, Cd.X (Sum.inr t))

end Cell

end RNatCell

end SymPlGH.Evaluation.Odd.Record
