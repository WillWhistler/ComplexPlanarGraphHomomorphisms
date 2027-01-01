module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidActProduct
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Chains.MidActRightComm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPtReadBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadPinPass
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinCrossedRead
public import SymPlGH.Evaluation.Odd.Codes.PinConst
public import SymPlGH.Evaluation.Odd.Fine.BankTransport
public import SymPlGH.Evaluation.Odd.Fine.PinKernelTensorComm
public import SymPlGH.Evaluation.Odd.Fine.RightSamePin
public import SymPlGH.Core.CarrierPassageTensorBlocks
public import SymPlGH.Evaluation.Odd.Fine.CellTurnTools
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The dual pin moves carry the turned pin cuts of the cell back to the pin of the factor (Section 15)

See Section 15.

On the pair word `Wᵛ W` of the cell, the cut of the copied pin `t₀` to the pin `p` is the block `B^(Wᵛ)(t₀, p)` of the
passage of the pairs of outer points past `Wᵛ`, beside the identity of `W`. The pin part of the dual moves of the
lifts is the block `(p, p')` of the passage of the pins past the pair word `Wᵛ ⊗ W`, in the order `[Wᵛ, W]`:
`Σ_y B^(Wᵛ)(y, p') ⊗ B^W(p, y)` (`passageBlock_cellPairPassMat_tensor`). The passages of the pairs of points past a
word are checkerboards of orthogonal projections (`pairPassage_magic`), so the blocks of `W` with a common input are
orthogonal and those with a common output sum to `1`. The turn of the pair read through the isometries `U` of the slot
piece and `U'` of its genuine dual piece, `T_c(X) = U' (Cap (Uᴴ X U) Cup)ᵀ U'ᴴ`, reverses the products whose right
factor keeps the range of `U` (`Fine.conjTurn_mul`). When it turns the cut on `Wᵛ` into the block `B^W(p, t₀)` beside
the identity of `Wᵛ`, and the reader `J` keeps the range of `U` and commutes with a matrix of that range whose turn
is the cut, the turned pin cuts are carried back:
`Σ_p T_c((B^(Wᵛ)(t₀, p) ⊗ 1) J) Bd(p', p) = (B^(Wᵛ)(t₀, p') ⊗ 1) T_c(J)`
(`RNatCell.turned_cellPinCut_pairMoves`, from `Fine.turned_pinCut_dualMoves₂`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

end SymPlGH.Evaluation.Odd.Fine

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

end RNatCell

end SymPlGH.Evaluation.Odd.Record
