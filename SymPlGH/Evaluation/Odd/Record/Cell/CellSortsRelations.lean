module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeCrossRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeft
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relations of the relative units with the pairs at the codes of the cell at the sorts (Lemma 15.17)

Lemma 15.17 and Section 13.

At the codes of the cell at the sorts given at their left letters (`sortsLeft`), the relative units `sortsRel`: the
scaled relative units of the codes of the cell. The relations of Section 13 at these new codes:

* `sortsLeft_relMixOpened` (`RelMixOpened`), `sortsLeft_relLeft` (`RelLeft`), `sortsLeft_relMix` (`RelMix`),
  `sortsLeft_relCross` (`RelCross`): those of the codes of the cell (`CellWordCode.relMixOpened`, `.relLeft`,
  `cellCode_relMix`, `CellSortCode.cable_relB`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y)
  (L : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))

open scoped Notation.YB Notation.PcY Notation.NY Notation.LObjY Notation.AlphY Notation.CBaseY

/-- **The relative units of the codes of the cell at the sorts** (Lemma 15.17): the scaled relative
units of the codes of
the cell. -/
def sortsRel : ∀ t, Matrix (cellCodes Y (Y.sortsLeft hper sc) t).code.H (S.outer.X false × S.outer.X true) ℂ
  | .grade => (sc .grade).K.relB
  | .centre => (sc .centre).K.relB
  | .comp j => (sc (.comp j)).K.relB

/-- **The coordinates of the opened words of the codes of the cell at the sorts as the pairs of points beside the
base words** (`CellWordCode.keptPairCoords`). -/
def sortsCoords : ∀ t, openedIdx S (cellCodes Y (Y.sortsLeft hper sc) t).word ≃
    (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (sc t).U)
  | .grade => CellWordCode.keptPairCoords (Y := Y) (U := (sc .grade).U)
  | .centre => CellWordCode.keptPairCoords (Y := Y) (U := (sc .centre).U)
  | .comp j => CellWordCode.keptPairCoords (Y := Y) (U := (sc (.comp j)).U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
