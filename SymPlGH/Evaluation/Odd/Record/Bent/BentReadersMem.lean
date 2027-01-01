module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMatesMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentTurnedLawsMem
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
/-!
# The reader laws of the pieces at the members below a corner, from the slot pieces and the genuine dual pieces
(Lemmas 15.17, 15.18 and 15.24)

Lemmas 15.17, 15.18 and 15.24.

The pieces are typed at the members `e` below a corner `c₀` (`BentCellPremises.PieceTypesMem`), and a reader is cut by
the member. A live piece is a reader slot piece or a genuine dual piece (`RNatCell.piece_cases_of_reading`). At the
slot pieces the reader law is the commutation of the reader cut by the member with the whole turned action of the
vacuum of its type at the member (`BentCellPremises.SlotsCommLeftOwnMem`, `BentCellPremises.SlotsCommRightOwnMem`), or
the summed law at the pins of the factors (`BentCellPremises.FactorPinsLeftSlotsMem`); at the genuine dual pieces it is
the same commutation (`BentCellPremises.MatesCommLeftMem`, `BentCellPremises.MatesCommRightMem`) or the pinned data
carried by a line (`BentCellPremises.PinDataLeftMatesMem`). The members are central (`RNatCell.MemberLaws`), which is
all the pinned laws use of the cut. Together they give the commutation with the whole turned actions at the members
(`BentCellPremises.wholeReadersLeftMem_of_slotsComm`, `BentCellPremises.wholeReadersRightMem_of_slotsComm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false


namespace SymPlGH.Evaluation.Odd.Record

open scoped Kronecker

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
  (E : X.ExtendedReaders)

open scoped Notation.Eb Notation.Ib Notation.Wb Notation.hWb Notation.Rb Notation.lawsb Notation.wW Notation.dW
  Notation.baseW Notation.rdW

variable {cell Np R' X E}

open scoped Notation.tyK_MLk_etc Notation.κc Notation.Pck_2 Notation.WTR_WTL Notation.vW Notation.SAB Notation.MbT_VsT

include Np in
set_option maxHeartbeats 300000 in
/-- **The left reader laws at the members from the commutation at the slot pieces and at the genuine dual pieces**
(Lemmas 15.17, 15.18 and 15.24). -/
theorem BentCellPremises.wholeReadersLeftMem_of_slotsMatesComm (B : BentCellPremises cell Np R' X E) (Mb : MbT)
    (vsel : VsT) (hP : B.PieceTypesMem Mb vsel) (hs : B.SlotsCommLeftOwnMem Mb vsel hP)
    (hm : B.MatesCommLeftMem Mb vsel hP) : B.WholeReadersLeftMem Mb vsel hP := by
  intro c₀ hc hζ e he a ha
  rcases piece_cases_of_reading hζ a with ⟨s, -, hp⟩ | ⟨b, j, -, hma⟩
  · exact hs c₀ hc hζ e he a ha ⟨s, hp⟩
  · exact hm c₀ hc hζ e he a ha ⟨b, j, hma⟩

include Np in
set_option maxHeartbeats 300000 in
/-- **The right reader laws at the members from the commutation at the slot pieces and at the genuine dual pieces**
(Lemmas 15.17, 15.18 and 15.24). -/
theorem BentCellPremises.wholeReadersRightMem_of_slotsComm (B : BentCellPremises cell Np R' X E) (Mb : MbT)
    (vsel : VsT) (hP : B.PieceTypesMem Mb vsel) (hs : B.SlotsCommRightOwnMem Mb vsel hP)
    (hm : B.MatesCommRightMem Mb vsel hP) : B.WholeReadersRightMem Mb vsel hP := by
  intro c₀ hc hζ e he a ha
  rcases piece_cases_of_reading hζ a with ⟨s, -, hp⟩ | ⟨b, j, -, hma⟩
  · exact hs c₀ hc hζ e he a ha ⟨s, hp⟩
  · exact hm c₀ hc hζ e he a ha ⟨b, j, hma⟩

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
