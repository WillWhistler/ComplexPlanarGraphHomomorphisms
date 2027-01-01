module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag

/-!
# The ranges of the pin-summed sub-codes are kept by the passages of the codes of the cell (Lemma 15.17)

Lemma 15.17 (the opening of a code is one copy), Lemma 15.17 (the passages keep the ranges).

* `RNatCell.DiagNatQ`: at the codes of the cell at the sorts and sub-code data of the comparison codes, the passage of
  every code through the word of a comparison code commutes with the range `emb (v vᴴ) embᴴ` of its sub-code: the
  premise of the cross laws at the sub-codes (`cellCrossLaws_diag`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The passages of the codes of the cell keep the ranges of the pin-summed sub-codes** (Lemma 15.17):
the passage of every code at the sorts through the word of a comparison code commutes with the range of the sub-code
of that comparison code in the opened coordinates of its word. -/
def DiagNatQ (Y : RNatCell S C finite) (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) : Prop :=
  ∀ s j (b b' : (cellCodes Y (Y.sortsLeft hper sc) s).code.H),
    passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
        (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b' *
      ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
        (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
        ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) =
    ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
        (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
        ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) *
      passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
        (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b'

/-- **The cross laws at the codes of the cell with the comparison codes on their pin-summed sub-codes**, from the cross
laws at the full codes and the ranges kept (`cellCrossLaws_diag`). -/
theorem diag_cross_laws (Y : RNatCell S C finite) (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
    (Lw : CrossLaws (cellCodes Y (Y.sortsLeft hper sc))) (hQ : Y.DiagNatQ hper sc kc Dd) :
    CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) :=
  Y.cellCrossLaws_diag hper sc kc Dd Lw hQ

end RNatCell

end SymPlGH.Evaluation.Odd.Record
