module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegForm
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMiddleRange
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramPointsOrth
public import SymPlGH.Evaluation.Odd.Codes.PlaceGramCentreParts
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeBlockMinimal
public import SymPlGH.Evaluation.Odd.Record.JointRightOfLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The middle identity at the copied pin of the first fused letter

See Lemma 15.17.

At the copied pin the middle action of the scaled legs is `Q_k = Σ_(a, b) (c E((a, b), k)) X_a ⊗ X_bᵀ`
(`middleAction_pinLegForm`, `E = cellRowE`) and the left legs have the traces of the unit,
`tr X_bᵀ = conj(η_b) / conj(c_S)` (`cellMidL_trace`). So for columns `g` with `g gᴴ g = k g`, `k` real, whose range
contains every first unit insertion `Eᴴ (v ⊗ η)`, the middle identity holds for every head `D ⊗ 1`
(`cellMid_shoreZero`, through `mid_of_legForm`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

section Generic

variable {Pn A H Z W : Type} [Fintype Pn] [Fintype A] [Fintype H] [Fintype Z] [Fintype W]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
