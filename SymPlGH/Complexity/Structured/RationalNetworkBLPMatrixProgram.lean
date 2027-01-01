module

public import SymPlGH.Complexity.Structured.RationalNetworkBLPOccurrenceRowProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPMarginalRowProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Source-paid BLP coefficient matrix from row annotations

Occurrence rows precede wire/label marginal rows. Every row carries
its physically framed variable annotations; the program prints the
complete rational matrix with the same row and column order.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPMatrixProgram.N := natBitEncoding
open RationalNetworkBLPMatrixProgram
abbrev RationalNetworkBLPMatrixProgram.NL := listBitEncoding N
abbrev RationalNetworkBLPMatrixProgram.Q := ratBitEncoding
abbrev RationalNetworkBLPMatrixProgram.QL := listBitEncoding Q
abbrev RationalNetworkBLPMatrixProgram.QLL := listBitEncoding QL
abbrev RationalNetworkBLPMatrixProgram.TripleEncoding := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalNetworkBLPMatrixProgram.Triples := listBitEncoding TripleEncoding
abbrev RationalNetworkBLPMatrixProgram.OccurrenceInput := prodBitEncoding N NL
abbrev RationalNetworkBLPMatrixProgram.MarginalInput := prodBitEncoding TripleEncoding Triples
abbrev RationalNetworkBLPMatrixProgram.OccurrenceInputs := listBitEncoding OccurrenceInput
abbrev RationalNetworkBLPMatrixProgram.MarginalInputs := listBitEncoding MarginalInput
abbrev RationalNetworkBLPMatrixProgram.Input := prodBitEncoding OccurrenceInputs MarginalInputs

/-- Print all occurrence and marginal rows in the supplied order. -/
noncomputable def rationalNetworkBLPMatrixProgram :
    Program
      (List (ℕ × List ℕ) ×
        List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)))
      (List (List ℚ)) Input QLL := by
  let occurrenceInputs :=
    projectFirst OccurrenceInputs MarginalInputs
  let marginalInputs :=
    projectSecond OccurrenceInputs MarginalInputs
  let occurrenceRows :=
    (mapFramedList rationalNetworkBLPOccurrenceRowProgram).comp
      occurrenceInputs
  let marginalRows :=
    (mapFramedList rationalNetworkBLPMarginalRowProgram).comp
      marginalInputs
  exact (appendFramedList QL).comp
    (occurrenceRows.fanout marginalRows)

/-- The program prints the occurrence rows followed by the marginal rows of the BLP coefficient
    matrix. -/
@[simp] theorem rationalNetworkBLPMatrixProgram_run
    (occurrenceInputs : List (ℕ × List ℕ))
    (marginalInputs :
      List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))) :
    rationalNetworkBLPMatrixProgram.run
      (occurrenceInputs, marginalInputs) =
        occurrenceInputs.map
          rationalNetworkBLPOccurrenceRowProgram.run ++
        marginalInputs.map
          rationalNetworkBLPMarginalRowProgram.run := by
  simp [rationalNetworkBLPMatrixProgram]

end SymPlGH.Complexity.Structured
