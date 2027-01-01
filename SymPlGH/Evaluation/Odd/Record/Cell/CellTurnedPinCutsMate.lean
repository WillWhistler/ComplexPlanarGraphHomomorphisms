module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedPinCuts
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWirePinTranspose
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned pin cuts of the cell when the turn of the pair is the mate of the pair word (Section 15)

See Section 15.

When the turn of the pair read through the isometries of the slot piece and of its genuine dual piece is the mate of
the pair word `Wᵛ W` on product matrices, `T_c(A ⊗ 1) = 1 ⊗ Aᵀ` and `T_c(1 ⊗ B) = Bᵀ ⊗ 1` (the letters read on `Fin q`),
the isometry of the slot piece is unitary and the reader commutes with the blocks of `W` into the copied pin beside the
identity of `Wᵛ`, the premises of `RNatCell.turned_cellPinCut_pairMoves` hold at the copied pin: the turn of the cut on
`Wᵛ` is the block of `W` with the pins exchanged, since the pin blocks of the dual wire are the transposes of those of
the wire (`RNatCell.cellWvPinBlock_eq_transpose`), and conversely (`RNatCell.turned_cellPinCut_pairMoves_of_mate`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

local notation "YB" => baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))

open scoped Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY


set_option hygiene false in
local notation "PWY" => (Fine.wordTy (YB) ((CBaseY) (cellWv Y)) × Fine.wordTy (YB) ((CBaseY) (cellW Y)))

set_option hygiene false in
local notation "oneW" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellW Y))) (Fine.wordTy (YB) ((CBaseY) (cellW Y))) ℂ)

set_option hygiene false in
local notation "oneV" =>
  (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (Fine.wordTy (YB) ((CBaseY) (cellWv Y))) ℂ)

open scoped Notation.cutV Notation.Tc

set_option hygiene false in
local notation "eV" => cellWireLetterEquiv Y true

set_option hygiene false in
local notation "eW" => cellWireLetterEquiv Y false

end RNatCell

end SymPlGH.Evaluation.Odd.Record
