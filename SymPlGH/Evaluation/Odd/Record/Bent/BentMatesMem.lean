module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.PinDataOfLine
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPieceSummedLaw
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.Piece.PieceRightPinLawSum
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSlotReadersLive
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The reader laws of the slot pieces and the genuine dual pieces at the members below a corner
(Lemmas 15.17, 15.18 and 15.24)

Lemmas 15.17, 15.18 and 15.24.

The pieces are typed at the members `e` below a corner `c₀` (`BentCellPremises.PieceTypesMem`), and a reader is cut by
the member. At the reader slot pieces the reader laws at the members are the commutation of the reader cut by the
member with the whole turned actions of the vacuum of its type at the member (`BentCellPremises.SlotsCommLeftOwnMem`,
`BentCellPremises.SlotsCommRightOwnMem`), or the summed laws at the pins of the factors
(`BentCellPremises.FactorPinsLeftSlotsMem`) or the pinned data carried by a line
(`BentCellPremises.PinDataLeftSlotsMem`); at the genuine dual pieces the same forms
(`BentCellPremises.MatesCommLeftMem`, `BentCellPremises.MatesCommRightMem`, `BentCellPremises.FactorPinsLeftMatesMem`,
`BentCellPremises.PinDataLeftMatesMem`).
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
/-- **The commutation of the cut readers of the reader slot pieces with the whole turned left actions at the members**
(Lemmas 15.17 and 15.24): at every member below a corner and every reader slot piece live there,
its reader cut by the member commutes with the whole turned left action of the vacuum of its type at the member. -/
def BentCellPremises.SlotsCommLeftOwnMem (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (∃ s : (Ib).datum.SlotPiece, (Ib).datum.slotMateEquiv.symm a = Sum.inl s) →
      (B.Cw.vacua.rH (tyK a).1 ◁ Pck a) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedLact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

include Np in
/-- **The commutation of the cut readers of the reader slot pieces with the whole turned right actions at the
members** (Lemmas 15.17 and 15.24). -/
def BentCellPremises.SlotsCommRightOwnMem (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (∃ s : (Ib).datum.SlotPiece, (Ib).datum.slotMateEquiv.symm a = Sum.inl s) →
      (Pck a ▷ B.Cw.vacua.rH (tyK a).1) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedRact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

include Np in
/-- **The commutation of the cut readers of the live genuine dual pieces with the whole turned left actions at the
members** (Section 15). -/
def BentCellPremises.MatesCommLeftMem (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (∃ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), a = (Ib).datum.smMateAt b j) →
      (B.Cw.vacua.rH (tyK a).1 ◁ Pck a) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedLact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

include Np in
/-- **The commutation of the cut readers of the live genuine dual pieces with the whole turned right actions at the
members** (Section 15). -/
def BentCellPremises.MatesCommRightMem (B : BentCellPremises cell Np R' X E) (Mb : MbT) (vsel : VsT)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (∃ (b : Fin (Ib).datum.letters) (j : Fin ((Ib).datum.readerCount b)), a = (Ib).datum.smMateAt b j) →
      (Pck a ▷ B.Cw.vacua.rH (tyK a).1) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedRact B.bp B.ξ (tyK a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
