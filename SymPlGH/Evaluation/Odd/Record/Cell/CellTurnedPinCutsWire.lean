module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedPinCutsMate
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedWireTurn
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The turned pin cuts of the cell through the reading of a fused letter on the wire word (Section 15)

See Section 15.

A slot piece and its genuine dual piece on the same fused letter `c` are read on the wire word `[wireDual, wire]` by
the reading of the fused letter (`wirePieceU`): the source pair `Ā ⊗ A` on the coordinates of the pair of the letter
(`ResolvedChargedData.wirePieceU_eq`). Read on the pair word `Wᵛ W` of the cell through the coordinates of the two
letters of the cell (`cellWireLetterEquiv`), this matrix is unitary
(`RNatCell.cellWirePieceU_unitary`, `RNatCell.cellWirePieceU_isometry`), and with the cap and the cup of the fused
letter the turn of the pair word is the mate of the pair word on product matrices
(`Fine.conjTurn_sourcePair_kron_one`, `Fine.conjTurn_sourcePair_one_kron`). So the premises of
`RNatCell.turned_cellPinCut_pairMoves_of_mate` hold on both shores, and the dual pin moves carry the turned pin cuts
back whenever the reader commutes with the blocks `B^W(p, t₀)` beside the identity of `Wᵛ`
(`RNatCell.turned_cellPinCut_pairMoves_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {Q P V : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

end ResolvedChargedData

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {N : FrobNewCodes S} {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (E : X.ExtendedReaders)

local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

open scoped Notation.CBaseY

set_option hygiene false in
local notation "PWY" => (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)))

set_option hygiene false in
local notation "oneW" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellW Y))) (Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ)

open scoped Notation.cutV

set_option hygiene false in
local notation "εC" => (cellWireLetterEquiv Y true).prodCongr (cellWireLetterEquiv Y false)

set_option hygiene false in
local notation "wL" => (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) c)

set_option hygiene false in
local notation "UC" => (X.wirePieceK R' E UL c).submatrix (εC) id

set_option hygiene false in
local notation "CapC" => (X.adjoinWireDatum E false).capLetterM (wL)

set_option hygiene false in
local notation "CupC" => (X.adjoinWireDatum E false).cupLetterM (wL)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
