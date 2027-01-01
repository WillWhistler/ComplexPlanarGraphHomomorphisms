module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroQuery
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScalar
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintCompiledDiagonal

/-!
# The physical repeated-scope factor is the original CSP factor

The literal public occurrence order determines the seed table. The
identification schedule merges repeated occurrences, and its terminal
permutation is still visible. Evaluating the resulting physical
diagonal at the correspondingly permuted first-variable selector
returns the original weighted-CSP factor times the explicit nonzero
shrinking-route scalar.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

/-- Applying the complete canonical identification schedule evaluates
the public CSP factor at the source assignment. -/
theorem PublicRepeatedScopeInput.schedule_globalValue
    {L : WeightedLanguage F d}
    (input : PublicRepeatedScopeInput L)
    (assignment : Fin (input.val.val.2 + 1) → Domain d) :
    (publicCompiledIdentificationSchedule
      (F := F) (d := d) input.val.val.1).applyTable
        input.seedTable
        (assignment ∘ publicFirstVariable input.val.val.1
          (input.val.val.2 + 1) input.val.property) =
      L.signature
        ⟨input.val.val.1.label, input.property.label_lt⟩
        (assignment ∘
          input.val.val.1.occurrenceVariable
            (input.val.val.2 + 1) input.val.property ∘
          Fin.cast input.property.scopeLength.symm) := by
  let item := input.val.val.1
  have h := publicConstraintSchedule_table_on_globalAssignment
    item (input.val.val.2 + 1) input.val.property
      (publicCompiledIdentificationSchedule
        (F := F) (d := d) item)
      (fun table => publicCompiledIdentificationSchedule_table
        (F := F) (d := d) item table)
      input.seedTable assignment
  change _ = input.seedTable
    (assignment ∘ item.occurrenceVariable
      (input.val.val.2 + 1) input.val.property) at h
  rw [h]
  rfl

end SymPlGH.Bridge
