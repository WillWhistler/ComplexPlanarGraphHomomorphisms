module

public import SymPlGH.Evaluation.Odd.Record.MatesCommTwisted
public import SymPlGH.Evaluation.Odd.Record.MatePieceBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The whole reader laws of the live genuine dual pieces at the atoms, by the mirror up to the twist
(Lemmas 15.16, 15.17 and 15.23)

Lemmas 15.16, 15.17 and 15.23.

The genuine dual piece of a reader slot is the mirror of the piece of the slot only at the atoms of the scalar letter
algebra, and the slot pieces commute with the whole turned actions only where they are live. At an atom `c₀` with
`∑ ζ c₀ = 1`, a live genuine dual piece has a live slot piece (`RecordDatum.ocut_wireSmReader_mateAt_eq_zero`), and
when the chosen vacua of the two pieces agree the slot piece commutes with the whole turned action of the vacuum of
the genuine dual piece. So the commutation of the live slot pieces at the atoms (the forms of
`BentCellPremises.SlotsCommRightOwn`, `BentCellPremises.SlotsCommLeftOwn`) and the mirror of the slot pieces at
the atoms give the commutation of the live genuine dual pieces with the whole turned actions
(`RNatCell.BentCellPremises.matesCommLeft_of_twistedMirrorsAt`,
`RNatCell.BentCellPremises.matesCommRight_of_twistedMirrorsAt`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false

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

open scoped Notation.Pck Notation.Zb_sd Notation.PHv Notation.mv

open scoped Notation.sm Notation.pj_mj Notation.atC

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
