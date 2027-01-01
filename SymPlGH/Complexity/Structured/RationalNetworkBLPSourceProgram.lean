module

public import SymPlGH.Complexity.Structured.RationalNetworkBLPMatrixProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPRHSProgram

/-!
# Source-paid normalized BLP base system

The occurrence and marginal row annotations already carry physical
frames. The same frames pay for the right-hand side, so one program
prints the full coefficient matrix and RHS from one input word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalNetworkBLPSourceProgram.N := natBitEncoding
open RationalNetworkBLPSourceProgram
abbrev RationalNetworkBLPSourceProgram.NL := listBitEncoding N
abbrev RationalNetworkBLPSourceProgram.Q := ratBitEncoding
abbrev RationalNetworkBLPSourceProgram.QL := listBitEncoding Q
abbrev RationalNetworkBLPSourceProgram.QLL := listBitEncoding QL
abbrev RationalNetworkBLPSourceProgram.U := unitBitEncoding
private abbrev UL := listBitEncoding U
abbrev RationalNetworkBLPSourceProgram.TripleEncoding := prodBitEncoding (prodBitEncoding N N) N
abbrev RationalNetworkBLPSourceProgram.Triples := listBitEncoding TripleEncoding
abbrev RationalNetworkBLPSourceProgram.OccurrenceInput := prodBitEncoding N NL
abbrev RationalNetworkBLPSourceProgram.MarginalInput := prodBitEncoding TripleEncoding Triples
abbrev RationalNetworkBLPSourceProgram.OccurrenceInputs := listBitEncoding OccurrenceInput
abbrev RationalNetworkBLPSourceProgram.MarginalInputs := listBitEncoding MarginalInput
abbrev RationalNetworkBLPSourceProgram.Input := prodBitEncoding OccurrenceInputs MarginalInputs
abbrev RationalNetworkBLPSourceProgram.Output := prodBitEncoding QLL QL

/-- Print the pooled BLP coefficient matrix and RHS together. -/
noncomputable def rationalNetworkBLPSourceProgram :
    Program
      (List (ℕ × List ℕ) ×
        List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)))
      (List (List ℚ) × List ℚ) Input Output := by
  let occurrenceInputs := projectFirst OccurrenceInputs MarginalInputs
  let marginalInputs := projectSecond OccurrenceInputs MarginalInputs
  let occurrenceMarkers :=
    (mapFramedList (constant OccurrenceInput U ())).comp
      occurrenceInputs
  let marginalMarkers :=
    (mapFramedList (constant MarginalInput U ())).comp
      marginalInputs
  let rhs := rationalNetworkBLPRHSProgram.comp
    (occurrenceMarkers.fanout marginalMarkers)
  exact rationalNetworkBLPMatrixProgram.fanout rhs

/-- The program prints the BLP coefficient matrix together with its right-hand side. -/
@[simp] theorem rationalNetworkBLPSourceProgram_run
    (occurrenceInputs : List (ℕ × List ℕ))
    (marginalInputs :
      List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))) :
    rationalNetworkBLPSourceProgram.run
      (occurrenceInputs, marginalInputs) =
      (rationalNetworkBLPMatrixProgram.run
        (occurrenceInputs, marginalInputs),
        rationalNetworkBLPRHSProgram.run
          (occurrenceInputs.map fun _ => (),
            marginalInputs.map fun _ => ())) := by
  simp [rationalNetworkBLPSourceProgram]

end SymPlGH.Complexity.Structured
