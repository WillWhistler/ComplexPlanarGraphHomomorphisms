module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag

/-!
# The codes of the cell with the comparison codes on their sub-codes, from the codes of the comparison sorts

See Lemma 15.17.

For the grade data, the centre data and two codes of the comparison sorts with sub-code data, the codes of the cell
at the sorts with the comparison codes on their sub-codes (`RNatCell.ownLeftD`) and the coordinates of their opened
words with the sub-codes as the pairs of points beside the base words (`RNatCell.ownCoordsD`), stated through the codes
of the cell at the sorts (`sortsLeftD`, `sortsCoordsD` at `cellSorts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The codes of the cell at the sorts with the comparison codes on their sub-codes** (Lemma 15.17): the
grade code, the code of the centre and the two codes of the comparison sorts, the latter on the sub-codes `Dd`, at their
left letters at a period above `2`. -/
abbrev RNatCell.ownLeftD (Y : RNatCell S C finite) (hper : 2 < period)
    (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
    (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j)) : RNatSort → LeftOpenedCode S :=
  Y.sortsLeftD hper (Y.cellSorts Hg Hz comp) kc Dd

/-- **The coordinates of the opened words of these codes** (`CellWordCode.keptPairCoords`): the pairs of points beside
the base words, the sub-codes keeping the words of the codes. -/
abbrev RNatCell.ownCoordsD (Y : RNatCell S C finite) (hper : 2 < period)
    (Hg : RNatCell.CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses) (Hz : RNatCell.CentreLetterData Y)
    (comp : Fin 2 → RNatCell.CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, RNatCell.CellDiagData Y (comp j).K (comp j).Pw (kc j)) :=
  Y.sortsCoordsD hper (Y.cellSorts Hg Hz comp) kc Dd

end SymPlGH.Evaluation.Odd.Record
