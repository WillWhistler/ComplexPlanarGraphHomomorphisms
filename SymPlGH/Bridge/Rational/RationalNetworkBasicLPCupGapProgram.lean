module

public import SymPlGH.Bridge.Rational.RationalPairedCupIndexedNormalizedSourceProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPSourceProgram

/-!
# Indexed cup query with a printed network BLP prefix

The network row annotations first print the pooled BLP base system.
The paired-cocycle indexed cup program then appends the
cup-null equations and computes its source-relative support gap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

set_option maxRecDepth 2048

abbrev N_rationalNetworkBasicLPCupGapProgram := natBitEncoding
abbrev NL_rationalNetworkBasicLPCupGapProgram := listBitEncoding N_rationalNetworkBasicLPCupGapProgram
abbrev Q_rationalNetworkBasicLPCupGapProgram := ratBitEncoding
abbrev QL_rationalNetworkBasicLPCupGapProgram := listBitEncoding Q_rationalNetworkBasicLPCupGapProgram
abbrev QLL_rationalNetworkBasicLPCupGapProgram := listBitEncoding QL_rationalNetworkBasicLPCupGapProgram
abbrev U_rationalNetworkBasicLPCupGapProgram := listBitEncoding unitBitEncoding
abbrev TripleEncoding_rationalNetworkBasicLPCupGapProgram := prodBitEncoding (prodBitEncoding N_rationalNetworkBasicLPCupGapProgram N_rationalNetworkBasicLPCupGapProgram) N_rationalNetworkBasicLPCupGapProgram
abbrev Triples_rationalNetworkBasicLPCupGapProgram := listBitEncoding TripleEncoding_rationalNetworkBasicLPCupGapProgram
abbrev OccurrenceInput_rationalNetworkBasicLPCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCupGapProgram NL_rationalNetworkBasicLPCupGapProgram
abbrev MarginalInput_rationalNetworkBasicLPCupGapProgram := prodBitEncoding TripleEncoding_rationalNetworkBasicLPCupGapProgram Triples_rationalNetworkBasicLPCupGapProgram
abbrev OccurrenceInputs_rationalNetworkBasicLPCupGapProgram := listBitEncoding OccurrenceInput_rationalNetworkBasicLPCupGapProgram
abbrev MarginalInputs_rationalNetworkBasicLPCupGapProgram := listBitEncoding MarginalInput_rationalNetworkBasicLPCupGapProgram
abbrev BasicAnnotations :=
  prodBitEncoding OccurrenceInputs_rationalNetworkBasicLPCupGapProgram MarginalInputs_rationalNetworkBasicLPCupGapProgram
abbrev Source_rationalNetworkBasicLPCupGapProgram := prodBitEncoding QLL_rationalNetworkBasicLPCupGapProgram NL_rationalNetworkBasicLPCupGapProgram
abbrev WithMarkers_rationalNetworkBasicLPCupGapProgram := prodBitEncoding Source_rationalNetworkBasicLPCupGapProgram U_rationalNetworkBasicLPCupGapProgram
abbrev EdgePair_rationalNetworkBasicLPCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCupGapProgram N_rationalNetworkBasicLPCupGapProgram
abbrev EdgePairs_rationalNetworkBasicLPCupGapProgram := listBitEncoding EdgePair_rationalNetworkBasicLPCupGapProgram
abbrev RationalNetworkBasicLPCupGapProgram.CupInput := prodBitEncoding WithMarkers_rationalNetworkBasicLPCupGapProgram EdgePairs_rationalNetworkBasicLPCupGapProgram
open RationalNetworkBasicLPCupGapProgram
abbrev Annotation_rationalNetworkBasicLPCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCupGapProgram Q_rationalNetworkBasicLPCupGapProgram
abbrev Annotations_rationalNetworkBasicLPCupGapProgram := listBitEncoding Annotation_rationalNetworkBasicLPCupGapProgram
abbrev RationalNetworkBasicLPCupGapProgram.AnnotatedInput := prodBitEncoding CupInput Annotations_rationalNetworkBasicLPCupGapProgram
abbrev Extra_rationalNetworkBasicLPCupGapProgram := prodBitEncoding AnnotatedInput U_rationalNetworkBasicLPCupGapProgram
abbrev Input_rationalNetworkBasicLPCupGapProgram := prodBitEncoding BasicAnnotations Extra_rationalNetworkBasicLPCupGapProgram

/-- Print the BLP prefix and compute the indexed cup support gap from
one physically framed input word. -/
noncomputable def rationalNetworkBasicLPCupGapProgram :
    Program
      ((List (ℕ × List ℕ) ×
          List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      ℚ Input_rationalNetworkBasicLPCupGapProgram Q_rationalNetworkBasicLPCupGapProgram := by
  let basicAnnotations := projectFirst BasicAnnotations Extra_rationalNetworkBasicLPCupGapProgram
  let extra := projectSecond BasicAnnotations Extra_rationalNetworkBasicLPCupGapProgram
  let basic := rationalNetworkBLPSourceProgram.comp
    basicAnnotations
  exact rationalPairedCupIndexedNormalizedGapProgram.comp
    (basic.fanout extra)

/-- The cup gap program computes the normalised gap of the paired cup system. -/
@[simp] theorem rationalNetworkBasicLPCupGapProgram_run
    (basicAnnotations :
      List (ℕ × List ℕ) ×
        List (((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ)))
    (extra :
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit) :
    rationalNetworkBasicLPCupGapProgram.run
      (basicAnnotations, extra) =
        rationalPairedCupIndexedNormalizedGapProgram.run
          (rationalNetworkBLPSourceProgram.run basicAnnotations,
            extra) := rfl

end SymPlGH.Bridge
