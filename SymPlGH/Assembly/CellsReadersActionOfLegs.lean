module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJLawsEvery
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPremises
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSourcesBridges
public import SymPlGH.Evaluation.Odd.Record.CompiledChoiceInputs
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersOnePoint
public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadersActionLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegsChart
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNaturalOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCompJ
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeInputsCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeCompress
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostUnitNorm
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandSquares
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLamHFix
public import SymPlGH.Assembly.CellsJLegsCrossOf
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsFieldsLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsCrossLLam
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsLamConj

/-!
# The ranked readers of the codes of every cell from the legs of the chart of the host letters

See Section 15.

At every cell the comparison codes act by the action with the pin moved of the legs of the chart of the host letters on
the wire twin of the two probes (`cellLegsAct` at `jHostChartW`): the opened words of the comparison codes are that of
the wire twin (`RNatCell.JLegsWords`), the chart is actual and carries its slot conjugates, the chart through `Λ`
crosses the right actions of the blocks (`CellsJLegsCross`, `cellsJLegsCross`) and its legs act as those of the chart on
the comparison codes, whose range `Λ ⊗ Λ` fixes, the codes of the cell are realized on their realization words with
their bridges, and their half-passages are read along the source. So with the natural dagger action of the slices
(`CellsJPlaceActions`), the counit traces of the slices (`CellsJTraceCounits`) and the right traces of the places
against the inverse passage of the block units, the block dimension times the trace of the unit (`CellsJPairCopies`),
every cell has the parts of the action of its comparison codes and a nonzero unit of its centre code
(`cellsReadersActionParts_of_legs`), hence the ranked readers of the codes of every cell
(`cellsRankedReadersAct_of_legs`, `cellsRankedReadersAct_of_legsActions`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open ComplexRecordData (carriedFibre)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (cell : RNatCell S C finite)
  (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)

/-- **The opened words of the comparison codes are that of the pair of wire twins of the two probes.** -/
abbrev JLegsWords : Prop :=
  ∀ j, (Dt (RNatSort.comp j)).word =
    RNatCell.keptWord cell ((cell.jRealWord ⊗ cell.jRealWord) ⊗ (cell.jRealWord ⊗ cell.jRealWord))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
