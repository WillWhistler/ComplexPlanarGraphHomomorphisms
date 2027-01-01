module

public import SymPlGH.Complexity.Structured.VariableLabelGroupedOccurrences
public import SymPlGH.Bridge.Finite.FiniteLabelGroupedPositionTable

/-!
# Uniform numeric position table for input-dependent labels

The unary bound may grow with the source instance. The grouped position
table and its forward and inverse adjacent words are all printed by
one standard TM2 each. Boundedness is required for the table to be a
permutation of every source occurrence; malformed rows remain in the
total machine's domain.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev N_variableLabelGroupedPositionTable := natBitEncoding
abbrev I_variableLabelGroupedPositionTable :=
  prodBitEncoding (listBitEncoding N_variableLabelGroupedPositionTable) unaryNatBitEncoding

/-- Source positions in grouped-output order for a variable unary
label bound. -/
noncomputable def variableLabelGroupedPositionTableProgram :
    Program (List ℕ × ℕ) (List ℕ)
      I_variableLabelGroupedPositionTable (listBitEncoding N_variableLabelGroupedPositionTable) :=
  (mapFramedList (projectFirst N_variableLabelGroupedPositionTable N_variableLabelGroupedPositionTable)).comp
    variableLabelGroupedOccurrencesProgram

/-- The grouped position table program lists the positions of each label. -/
@[simp] theorem variableLabelGroupedPositionTableProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelGroupedPositionTableProgram.run
        (incidence, bound) =
      (variableLabelGroupedOccurrencesProgram.run
        (incidence, bound)).map Prod.fst :=
  rfl

/-- The complete numeric adjacent word is printed uniformly for all
unary bounds and all source row lengths, including zero. -/
noncomputable def variableLabelGroupedNumericWordProgram :
    Program (List ℕ × ℕ) (List ℕ)
      I_variableLabelGroupedPositionTable (listBitEncoding N_variableLabelGroupedPositionTable) :=
  adjacentWordFromFramedTable.comp
    variableLabelGroupedPositionTableProgram

/-- The grouped numeric word program computes the grouped word. -/
@[simp] theorem variableLabelGroupedNumericWordProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelGroupedNumericWordProgram.run
        (incidence, bound) =
      adjacentWordFromFramedTable.run
        (variableLabelGroupedPositionTableProgram.run
          (incidence, bound)) :=
  rfl

/-- The reverse word implements the inverse of the grouped position
table, as needed for annular assignment pullback. -/
noncomputable def variableLabelGroupedInverseNumericWordProgram :
    Program (List ℕ × ℕ) (List ℕ)
      I_variableLabelGroupedPositionTable (listBitEncoding N_variableLabelGroupedPositionTable) :=
  (reverseFramedList N_variableLabelGroupedPositionTable).comp
    variableLabelGroupedNumericWordProgram

/-- The grouped inverse word program computes the inverse grouped word. -/
@[simp] theorem variableLabelGroupedInverseNumericWordProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelGroupedInverseNumericWordProgram.run
        (incidence, bound) =
      (variableLabelGroupedNumericWordProgram.run
        (incidence, bound)).reverse :=
  rfl

/-- The inverse word program sends the empty word to the empty word. -/
@[simp] theorem variableLabelGroupedInverseNumericWordProgram_nil
    (bound : ℕ) :
    variableLabelGroupedInverseNumericWordProgram.run
        ([], bound) = [] := by
  simp [variableLabelGroupedInverseNumericWordProgram_run,
    variableLabelGroupedNumericWordProgram_run,
    variableLabelGroupedPositionTableProgram_run,
    variableLabelGroupedOccurrencesProgram_run,
    adjacentWordFromFramedTable_run,
    SymPlGH.Complexity.TM2ThreadedListFold.stateAfter]

end SymPlGH.Bridge
