module

public import SymPlGH.Complexity.Structured.RationalCoboundaryRowsProgram
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Physical BLP occurrence-normalization row

Each supplied variable annotation names its occurrence. The program
prints one indicator coefficient per physically framed annotation.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPOccurrenceRowProgram.N := natBitEncoding
open RationalNetworkBLPOccurrenceRowProgram
abbrev RationalNetworkBLPOccurrenceRowProgram.Q := ratBitEncoding
abbrev RationalNetworkBLPOccurrenceRowProgram.NL := listBitEncoding N
abbrev RationalNetworkBLPOccurrenceRowProgram.QL := listBitEncoding Q

/-- Print one occurrence indicator as a rational coefficient. -/
noncomputable def rationalNetworkBLPOccurrenceCellProgram :
    Program (ℕ × ℕ) ℚ (prodBitEncoding N N) Q :=
  rationalIndicatorProgram.comp equal

/-- The occurrence cell is one when the vertex is the occurrence and zero otherwise. -/
@[simp] theorem rationalNetworkBLPOccurrenceCellProgram_run
    (vertex tupleOccurrence : ℕ) :
    rationalNetworkBLPOccurrenceCellProgram.run
        (vertex, tupleOccurrence) =
      if vertex = tupleOccurrence then 1 else 0 := by
  simp [rationalNetworkBLPOccurrenceCellProgram]

/-- Print the complete occurrence row from framed variable indices. -/
noncomputable def rationalNetworkBLPOccurrenceRowProgram :
    Program (ℕ × List ℕ) (List ℚ)
      (prodBitEncoding N NL) QL :=
  retainedWordRow rationalNetworkBLPOccurrenceCellProgram

/-- The occurrence row of a vertex has coefficient one at the tuples of that occurrence and zero
    elsewhere. -/
@[simp] theorem rationalNetworkBLPOccurrenceRowProgram_run
    (vertex : ℕ) (tupleOccurrences : List ℕ) :
    rationalNetworkBLPOccurrenceRowProgram.run
        (vertex, tupleOccurrences) =
      tupleOccurrences.map fun occurrence =>
        if vertex = occurrence then 1 else 0 := by
  simp [rationalNetworkBLPOccurrenceRowProgram]

end SymPlGH.Complexity.Structured
