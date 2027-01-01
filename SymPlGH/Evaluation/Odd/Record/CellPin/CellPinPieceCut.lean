module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinMove
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Fine.RightSamePin
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# On the head cut of a piece, the pin passage through `Wᵛ` is a single pin (Lemma 15.17)

Lemma 15.17 (the operation sends the c copy of the input to the c summand of the output, and puts the c
copy on the c summand of the middle; use this transported index at the far end of a passage).

The head cut of a refined piece reads on its landing cut as `F ⊗ 1` on the head letter, `F = B_(t₀ p)` the block of
the passage of the pins through `Wᵛ` from the pin `p` under which the piece lies to the copied point pair `t₀`
(`kron_one_mul_copyRowCuts`). For a right leg read at the copied point pair only (`R_(s, a) = B_(t₀ s) B_(t₀ s) X_a
B_(t₀ s)`, `cellMidR_legR_of_cut`), the slice `Mid_s` of the action in the middle at the pin `s` satisfies
`(F ⊗ 1) Mid_s (B_(t s) ⊗ 1) = [s = p ∧ t = t₀] (F ⊗ 1) Mid_s`
(`RNatCell.pairReadAll_midTensor_slice_cut_of_legSupport`): on the range of the piece the pins pass `Wᵛ` by a
permutation sending `p` to `t₀`, and the action with the pin moved to `t` is the slice at `p` for `t = t₀` and zero
otherwise (`RNatCell.pairReadAll_midTensor_pinAct_cut_of_legSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY Notation.MidS

local notation "I1" => (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)

open scoped Notation.LfB

set_option hygiene false in
local notation "MdS" h:max s:max => Fine.midSlice (cellAppendEquiv Y (cellWv Y) (cellW Y))
  (cellAppendEquiv Y (cellWv Y) (X₁ ⊗ X₂)) (cellAppendEquiv Y (cellWv Y ⊗ (X₁ ⊗ X₂)) (cellW Y))
  (Matrix.of fun w u => pairReadAll Y (Chains.midTensor r l) (s, w) (s, u)) h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
