module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedFusedWhole
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation

/-!
# The laws of the turned pair actions at the members below a corner (Lemmas 15.17 and 15.24)

Lemmas 15.17 and 15.24.

The pieces are typed at the members `e` below a corner `c₀` (`RNatCell.BentCellPremises.PieceTypesMem`). The laws of
the turned pair actions at the members (`RNatCell.BentCellPremises.TurnedLawsMem`) split as at the corner:
* the contraction identities of the turned one-letter actions of the host of the type of a piece at a member, after the
  cut by the incidence of the corner type, from the uncut module laws of the whole turned actions
  (`RNatCell.BentCellPremises.turnedContractsMem_of_whole`);
* the left and right reader laws of the pieces live at a member, the reader cut by the member
  (`RNatCell.BentCellPremises.TurnedReadersLeftMem`, `RNatCell.BentCellPremises.TurnedReadersRightMem`), from the
  commutation of the cut readers with the whole turned actions (`RNatCell.BentCellPremises.WholeReadersLeftMem`,
  `RNatCell.BentCellPremises.WholeReadersRightMem`).
Together they give the laws at the members (`RNatCell.BentCellPremises.turnedLawsMem_of_whole`).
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
open RecordDatum RecordDatum.WholeLifts


/-! ### The turned laws at the members below a corner -/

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

set_option hygiene false in
local notation "tyKm" => B.Cw.vacua.cornerTy (rdW) e (B.pieceTyMem Mb vsel hP hc hζ he) (B.cornerType hc)

open scoped Notation.κc

set_option hygiene false in
local notation "MLk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedLact B.bp B.ξ (tyKm a).1 (tyKm a).2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

set_option hygiene false in
local notation "MRk" a:max =>
  RecordDatum.wordRd (lawsb) (B.Cw.vacua.turnedFusedRact B.bp B.ξ (tyKm a).1 (tyKm a).2.2.1 B.hH
    (B.Fl.side dW (base := baseW) a))

open scoped Notation.Pck_2 Notation.WTR_WTL Notation.SAB

include Np in
/-- **The contraction identities of the turned one-letter actions at the members below every
corner** (Lemmas 15.17 and 15.24): at every corner read as `1`, every member below it and every
piece live at the member, after the cut by the
incidence of the corner type, the turned left action cut by the first block of the type of the piece at the member and
the turned right action cut by its second block. -/
def BentCellPremises.TurnedContractsMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      B.Cw.vacua.TurnedContractLaws B.bp B.ξ (κc) (tyKm a).1 B.hH (tyKm a).2.1 (tyKm a).2.2.1

include Np in
/-- **The commutation of the readers cut by the members with the whole turned left actions**
(Lemmas 15.17 and 15.24): at
every corner, every member below it and every piece live at the member, the reader cut by the member carried to the
fused pair word of the piece commutes with the whole turned left action of the vacuum of its type. -/
def BentCellPremises.WholeReadersLeftMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (B.Cw.vacua.rH (tyKm a).1 ◁ Pck a) ≫
          RecordVacua.wholeFusedLact B.bp B.ξ (tyKm a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedLact B.bp B.ξ (tyKm a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

include Np in
/-- **The commutation of the readers cut by the members with the whole turned right actions**
(Lemmas 15.17 and 15.24). -/
def BentCellPremises.WholeReadersRightMem (B : BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop)
    (vsel : ((Rb).Reg → (Ib).L.K) → Fin (Ib).datum.slotMatePieces → B.Cw.vacua.V)
    (hP : B.PieceTypesMem Mb vsel) : Prop :=
  ∀ c₀ (hc : (SAB).IsAtom c₀) (hζ : ∑ i, (Rb).reading i * c₀ i = 1) (e : (Rb).Reg → (Ib).L.K) (he : Mb c₀ e)
    (a : Fin (Ib).datum.slotMatePieces), ocut (Rb) e (rdW a) ≠ 0 →
      (Pck a ▷ B.Cw.vacua.rH (tyKm a).1) ≫
          RecordVacua.wholeFusedRact B.bp B.ξ (tyKm a).1 B.hH (B.Fl.side dW (base := baseW) a) =
        RecordVacua.wholeFusedRact B.bp B.ξ (tyKm a).1 B.hH (B.Fl.side dW (base := baseW) a) ≫ Pck a

end RNatCell

end Bent

end SymPlGH.Evaluation.Odd.Record
