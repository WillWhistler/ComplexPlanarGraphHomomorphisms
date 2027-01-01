module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestOf
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassageE
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyPassage
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentCarry
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellUse
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeOwnPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
/-!
# The words of the codes of the cell at the sorts

Lemmas 15.16 and 15.17.

`RNatCell.sortWords`: the words of the codes of the cell at the sorts (the grade code, the code of the centre and the
comparison codes), the words over which the presentation identity at the single-lift cables is stated at the cell's
own codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

/-- **The words of the codes of the cell at the sorts**: the grade code, the code of the centre and the comparison
codes. -/
def sortWords (Y : RNatCell S C finite) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
    (Hz : CentreLetterData Y) (comp : Fin 2 → CellSortCode Y) :
    RNatSort → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)) :=
  fun t => (Y.cellSorts Hg Hz comp t).U

end RNatCell

end SymPlGH.Evaluation.Odd.Record
