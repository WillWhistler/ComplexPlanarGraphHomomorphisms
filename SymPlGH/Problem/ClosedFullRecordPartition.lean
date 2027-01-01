module

public import SymPlGH.Problem.FullRecordCoefficientReferences
public import SymPlGH.Problem.Record.RecordActivePartition

/-!
# Evaluate the coupled partition of the emitted closed owner record
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.UnitEquation SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.TwoSorted PlanarCounting.Statement
open scoped Classical NumberField BigOperators

variable {Context Kind : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) {bits : BitEncoding Context}
  (closed : Program Context (Option (ClosedOwnerVM Kind a w cols)) bits
    (optionBitEncoding (closedOwnerVMBits kindBits a w cols)))
  (catalogue : Program Context PaidCoefficientCatalogue bits paidCoefficientCatalogueBits)
  (positive : 0 < cols) (column : Fin cols) (fallbackVM : ClosedOwnerVM Kind a w cols)

local notation "VM" => ClosedOwnerVM Kind a w cols
local notation "Full" => CheckerboardClosedFullRecord Kind a w cols
local notation "FullBits" => checkerboardClosedFullRecordBits kindBits a w cols
local notation "Close" => checkerboardClosedFullRecordProgram kindBits closed catalogue positive column fallbackVM
local notation "Coefficients" => checkerboardClosedFoldedCoefficientsProgram kindBits column
private abbrev N := natBitEncoding

set_option maxRecDepth 2600 in
/-- The common chart uses the actual two-root report and the original
paid catalogue. Lowering adds the resolved coefficient references. -/
theorem checkerboardClosedFullRecordProgram_atCompiledVM
    (x : Context) (vm : VM) (recipes : TerminalFoldedCoefficientRecord)
    (printed : closed.run x = some vm) (lowered : (Coefficients).run vm = some recipes) :
    let out : Full := ((vm.1,catalogue.run x),(terminalWordOwnerFullTapeProgram kindBits positive).run
      (vm.1,(catalogue.run x).2),recipes)
    (Close).run x = some out ∧
      ValidTerminalFoldedReferences recipes.1 vm.1.1.2.1.1.1.1.1 recipes.2.2 := by
  intro out
  have actual : (Close).run x = some out := by
    rw [checkerboardClosedFullRecordProgram_run,printed,Option.bind_some,lowered,Option.map_some]
  refine ⟨actual,?_⟩
  exact checkerboardClosedFullRecordProgram_coefficientReferences kindBits closed catalogue positive
    column fallbackVM x out actual

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ} (F : ExactFieldPresentation)

local notation "P" => F.toMatrixValuePresentation d
local notation "K" => SymPlGH.Statement.Presentation.K (F.toMatrixValuePresentation d)
local notation "Ledger" => ScalarLedger G k
local notation "LedgerBits" => scalarLedgerBits G k
local notation "Labels" => listBitEncoding (finBitEncoding d)

end SymPlGH.Record
