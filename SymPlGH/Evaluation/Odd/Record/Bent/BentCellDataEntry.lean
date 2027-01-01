module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentCellDataOwn
public import SymPlGH.Evaluation.Odd.Record.EntryBentClosed
public import SymPlGH.Evaluation.Odd.Record.R.RNatCapFrameBent

/-!
# The complete entries and the cap tests at every record frame from the data of the host of the cell

See Section 15.

The data of the host of the cell (`RNatBentCellData`) give the cell premises and the corner data at every record frame
(`rnatBentInputs_of_cellData`); hence the parts of the complete entries (`rnatEntry_of_cellData`) and the programs of
the cap tests (`rnatCapTests_of_cellData`) at every record frame. With the member laws, the route entry at the class
corners gives the complete entries (`rnatEntry_of_cellDataMem`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The cell premises and the corner data at every record frame from the data of the host of the cell**
(Section 15). -/
theorem rnatBentInputs_of_cellData (h : RNatBentCellData) : RNatBentInputs :=
  rnatBentInputs_of_own (rnatBentCellsOwn_of_data h)

/-- **The parts of the complete entries at every record frame from the data of the host of the cell**
(Section 15). -/
theorem rnatEntry_of_cellData (h : RNatBentCellData) : RNatEntry :=
  rnatEntry_of_bentInputs (rnatBentInputs_of_cellData h)

/-- **The programs of the cap tests at every record frame from the data of the host of the cell**
(Section 15). -/
theorem rnatCapTests_of_cellData (h : RNatBentCellData) : RNatCapTests :=
  rnatCapTests_of_frameInputs (rnatCapFrameInputsAt_of_cells (rnatBentCells_of_cellData h))

end SymPlGH.Evaluation.Odd.Record
