module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeReaderMates
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterMirrorOf
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedMirrorPerm
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws

public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole reader laws of the genuine dual pieces from those of the slot pieces by the mirror of the vacua
(Section 15)

Lemmas 15.17 and 15.18 (the vacuum and its Frobenius cup; the mate on the dual pair, bending through the cup of the
pair; the dual readers; the genuine dual piece of a slot is the mate of its piece).

* `RecordDatum.RecordVacua.wholeLetterMirrorP_of_cellParts`: **the whole turned actions on the letters are mirrors of
  each other** for a self-pairing `PH` of the host when the projection of the vacuum is its own mate for `PH` and the
  cap of `PH` cut by it is the Frobenius form (so the product, the unit and the projection are their own mirrors), the
  turned side actions are mirrors of each other and the scale is real;
* `RNatCell.BentCellPremises.MatesCommLeft`, `RNatCell.BentCellPremises.MatesCommRight`: the commutation of the cut
  reader of every live genuine dual piece with the whole turned left (right) action of the vacuum of its type;
* `RNatCell.BentCellPremises.matesCommLeft_of_mirrors`, `RNatCell.BentCellPremises.matesCommRight_of_mirrors`: they
  hold when every piece is on the side `true`, the whole turned actions are mirrors at every vacuum for self-pairings
  of the hosts, the genuine dual piece of each slot is the adjoint of the mate of the slot piece, and the slot pieces
  satisfy the other law at every vacuum.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

namespace RecordDatum

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d} {ξ : L.K}

end RecordVacua

end RecordDatum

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

set_option maxHeartbeats 800000

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
