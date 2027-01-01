module

public import SymPlGH.Problem.Checkerboard.CheckerboardClosedFullRecord

/-!
# Check the saved coefficient dependencies of a successful terminal read
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {Kind Context : Type} {a w cols : ℕ} (kindBits : BitEncoding Kind) {bits : BitEncoding Context}
  (closed : Program Context (Option (ClosedOwnerVM Kind a w cols)) bits
    (optionBitEncoding (closedOwnerVMBits kindBits a w cols)))
  (catalogue : Program Context PaidCoefficientCatalogue bits paidCoefficientCatalogueBits)

set_option maxRecDepth 2600 in
/-- The coefficient references of the closed full record. -/
theorem checkerboardClosedFullRecordProgram_coefficientReferences (positive : 0 < cols)
    (column : Fin cols) (fallback : ClosedOwnerVM Kind a w cols) (x : Context)
    (out : CheckerboardClosedFullRecord Kind a w cols)
    (printed : (checkerboardClosedFullRecordProgram kindBits closed catalogue positive column fallback).run x =
        some out) :
    ValidTerminalFoldedReferences out.2.2.1 (out.1.1.1.2.1).1.1.1.1 out.2.2.2.2 := by
  rw [checkerboardClosedFullRecordProgram_run] at printed
  obtain ⟨vm,_,rewritten⟩ := Option.bind_eq_some_iff.mp printed
  obtain ⟨record,loaded,rfl⟩ := Option.map_eq_some_iff.mp rewritten
  rw [checkerboardClosedFoldedCoefficientsProgram_run,terminalFoldedCoefficientRecordProgram_success] at loaded
  exact loaded.2.2.2

end SymPlGH.Record
