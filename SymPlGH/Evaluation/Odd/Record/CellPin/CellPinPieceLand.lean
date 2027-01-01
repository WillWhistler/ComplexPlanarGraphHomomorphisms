module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinPieceCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPinnedSquareLift
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Basic.Complex.Basic
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPinMove
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The host keeps the landing of a piece, and the per-piece left law (Lemma 15.17)

See Lemma 15.17.

Let the host blocks `W_s` keep the ranges of the head cuts, `W_s (1 ⊗ F_m) = F_m W_s (1 ⊗ F_m)` with
`F_m = B^(Wᵛ)_(t₀ m) ⊗ 1` (the vanishing corner). With the naturality of the host at `t₀`,
`F_s W_s = W_s ∑_m B^B_(m s) ⊗ F_m`, the passage of the pins through the host word lands every piece on its own pin:
`W_s (B^B_(m s) ⊗ F_m) = 0` for `m ≠ s` (`Record.land_of_preserve`, `RNatCell.pairReadAll_host_land_of_preserve`).
With the same-pin law after the head cuts this is the per-piece left law
`W_q (B^B_(p q) ⊗ F_p Mid_p) = [q = p] F_p Mid_p W_p` (`Record.pieceLaw_of_land`,
`RNatCell.pairReadAll_midTensor_pieceLaw_of_preserve`).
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

section Generic

variable {T μ β : Type} [Fintype T] [DecidableEq T] [Fintype μ] [DecidableEq μ] [Fintype β] [DecidableEq β]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY Notation.MidS Notation.LfB Notation.WL_3

set_option hygiene false in
local notation "IB" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) B)) (Fine.wordTy (YB) ((CBaseY) B)) ℂ)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
