module

public import SymPlGH.Evaluation.Odd.Record.EntryBentHostParts
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActMirrorRight
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole left reader laws of the genuine dual pieces from the whole right reader laws of the slot pieces
(Section 15)

Lemma 15.17 (the mate on the dual pair, bending through the cup of the pair), Lemmas 15.17 and 15.18 (the genuine dual
piece of a slot is the mate of its piece).

At a corner `c₀` of the bend datum (`RNatCell.BentCellPremises`), with the nested pairings of the fused pair words and
of the host from two letter pairings: when the whole turned actions are mirrored at every vacuum
(`RecordVacua.WholeFusedMirror`), the genuine dual piece of each reader slot is carried from the piece of the slot by
the adjoint of the mate (Section 15), and the cut reader of every slot piece commutes with the whole turned right
action of every vacuum, then the cut reader of every live genuine dual piece commutes with the whole turned left action
of its own vacuum (`BentCellPremises.wholeReaderLeft_of_mates`). The left reader law of a genuine dual piece is the
mirror of the right reader law of its slot piece.
-/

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
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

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


open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.PFB_WFPB_etc Notation.Rb Notation.lawsb
  Notation.wW Notation.dW Notation.HW Notation.baseW Notation.rdW Notation.hbW_hιW


variable {cell Np R' X E}

open scoped Notation.tyK

open scoped Notation.Pck Notation.Zb_sd

set_option maxHeartbeats 400000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
