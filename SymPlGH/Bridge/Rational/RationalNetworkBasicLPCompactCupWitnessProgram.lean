module

public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupClearedProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedLPWitnessProgram

/-!
# Costed witness check for the compact cup-constrained BLP source

The compact physical input prints the complete normalized rational
BLP and cup system. A supplied rational vector is then checked against
that same source, including all equality rows and nonnegative unit
mass.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

set_option maxRecDepth 2048

abbrev N_rationalNetworkBasicLPCompactCupWitnessProgram := natBitEncoding
abbrev NL_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding N_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Q_rationalNetworkBasicLPCompactCupWitnessProgram := ratBitEncoding
abbrev QL_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding Q_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev QLL_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding QL_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev U_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding unitBitEncoding
abbrev EndPair_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupWitnessProgram N_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev TripleEncoding_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupWitnessProgram N_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Triples_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding TripleEncoding_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev WireEncoding_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupWitnessProgram Triples_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Wires_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding WireEncoding_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev OccurrencePart_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupWitnessProgram NL_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev MarginalPart_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupWitnessProgram Wires_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev RationalNetworkBasicLPCompactCupWitnessProgram.Compact := prodBitEncoding OccurrencePart_rationalNetworkBasicLPCompactCupWitnessProgram MarginalPart_rationalNetworkBasicLPCompactCupWitnessProgram
open RationalNetworkBasicLPCompactCupWitnessProgram
abbrev Source_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding QLL_rationalNetworkBasicLPCompactCupWitnessProgram NL_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev WithMarkers_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding Source_rationalNetworkBasicLPCompactCupWitnessProgram U_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev EdgePair_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupWitnessProgram N_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev EdgePairs_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding EdgePair_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev RationalNetworkBasicLPCompactCupWitnessProgram.CupInput := prodBitEncoding WithMarkers_rationalNetworkBasicLPCompactCupWitnessProgram EdgePairs_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Annotation_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupWitnessProgram Q_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Annotations_rationalNetworkBasicLPCompactCupWitnessProgram := listBitEncoding Annotation_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev RationalNetworkBasicLPCompactCupWitnessProgram.AnnotatedInput := prodBitEncoding CupInput Annotations_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Extra_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding AnnotatedInput U_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev CupSourceInput := prodBitEncoding Compact Extra_rationalNetworkBasicLPCompactCupWitnessProgram
abbrev Input_rationalNetworkBasicLPCompactCupWitnessProgram := prodBitEncoding CupSourceInput QL_rationalNetworkBasicLPCompactCupWitnessProgram

/-- Check a supplied rational point against the computed compact
normalized CBLP source. -/
noncomputable def rationalNetworkBasicLPCompactCupWitnessProgram :
    Program
      ((((List Unit × List ℕ) ×
          (List Unit ×
            List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit)) ×
        List ℚ)
      Bool Input_rationalNetworkBasicLPCompactCupWitnessProgram boolBitEncoding := by
  let sourceInput := projectFirst CupSourceInput QL_rationalNetworkBasicLPCompactCupWitnessProgram
  let vector := projectSecond CupSourceInput QL_rationalNetworkBasicLPCompactCupWitnessProgram
  let source := rationalNetworkBasicLPCompactCupSourceProgram.comp
    sourceInput
  exact rationalNormalizedLPWitnessProgram.comp
    (source.fanout vector)

set_option maxHeartbeats 300000 in
/-- The witness check program decides whether the supplied witness satisfies the compact
    cup-constrained basic LP. -/
@[simp] theorem rationalNetworkBasicLPCompactCupWitnessProgram_run
    (sourceInput :
      ((List Unit × List ℕ) ×
        (List Unit ×
          List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
    (vector : List ℚ) :
    rationalNetworkBasicLPCompactCupWitnessProgram.run
      (sourceInput, vector) =
        rationalNormalizedLPWitnessProgram.run
          (rationalNetworkBasicLPCompactCupSourceProgram.run
            sourceInput, vector) := rfl

end SymPlGH.Bridge
