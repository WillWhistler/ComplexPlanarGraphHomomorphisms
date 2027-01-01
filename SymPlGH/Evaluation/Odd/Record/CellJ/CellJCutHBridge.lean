module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActOnSquare
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActCarries
public import SymPlGH.Evaluation.Odd.Codes.LiftLegPinLiteral
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the form at the copied pin is the passage of the cut code (Lemma 15.17)

See Lemma 15.17.

* `RNatCell.cellPinOnPass_contract_pin`: the passage of a new code through the pin and the first wire twin, contracted
  against a column at a row of the copied pin, is the passage of the code through the coordinates of the first wire
  twin at the copied pin, when the pin passage is literal there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.CBaseY Notation.XW

/-- **The passage of a new code through the pin and the first wire twin, at a row of the copied pin and contracted
against a column, is the passage of the code through the coordinates of the first wire twin** (Lemma 15.17), when the
passage of the pins is literal at the copied pin. -/
theorem cellPinOnPass_contract_pin (Os : OpenedCode S) (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (hL : ∀ k g u, successiveCarrierPassage (oldMix S Os.code Os.word Os.emb false)ᴴ
        (oldMix S Os.code Os.word Os.emb true)ᴴ (cellPairPt S, k) (g, u) =
      if k = g ∧ u = cellPairPt S then 1 else 0)
    (φ : openedIdx S (keptWord Y Y.jWord) → ℂ) (a : Fine.wordTy (YB) ((CBaseY) (XW)) × Fine.wordTy (YB) ((CBaseY) (XW)))
    (y y₁ : Os.code.H) :
    ∑ w, φ w * cellPinOnPass Y hw Os ((cellPinProdE Y hw).symm (cellPairPt S, a), y) (y₁, w) =
      ∑ w₁, φ ((cellPinProdE Y hw).symm (cellPairPt S, (w₁, a.2))) * cellWordCodePass Y Os (XW) (a.1, y) (y₁, w₁) :=
  Codes.reindex_liftLegPass_pinLiteral_contract (Equiv.cast (congrArg (openedIdx S) hw)) (cellMidE Y (XW) (XW))
    _ (cellWordCodePass Y Os (XW)) (cellPairPt S) hL φ a y y₁

end RNatCell

end SymPlGH.Evaluation.Odd.Record
