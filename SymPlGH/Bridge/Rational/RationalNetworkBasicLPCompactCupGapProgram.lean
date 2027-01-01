module

public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCupGapProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPRowAnnotationsProgram

/-!
# Indexed cup query from compact network BLP tables

The compact network table expands to all BLP row annotations, then
prints the normalized BLP matrix and RHS, appends the indexed signed
cup equations, and computes the source-relative support gap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

set_option maxRecDepth 2048

abbrev N_rationalNetworkBasicLPCompactCupGapProgram := natBitEncoding
abbrev NL_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding N_rationalNetworkBasicLPCompactCupGapProgram
abbrev Q_rationalNetworkBasicLPCompactCupGapProgram := ratBitEncoding
abbrev QL_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding Q_rationalNetworkBasicLPCompactCupGapProgram
abbrev QLL_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding QL_rationalNetworkBasicLPCompactCupGapProgram
abbrev U_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding unitBitEncoding
abbrev EndPair_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupGapProgram N_rationalNetworkBasicLPCompactCupGapProgram
abbrev TripleEncoding_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupGapProgram N_rationalNetworkBasicLPCompactCupGapProgram
abbrev Triples_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding TripleEncoding_rationalNetworkBasicLPCompactCupGapProgram
abbrev WireEncoding_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupGapProgram Triples_rationalNetworkBasicLPCompactCupGapProgram
abbrev Wires_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding WireEncoding_rationalNetworkBasicLPCompactCupGapProgram
abbrev OccurrencePart_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupGapProgram NL_rationalNetworkBasicLPCompactCupGapProgram
abbrev MarginalPart_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupGapProgram Wires_rationalNetworkBasicLPCompactCupGapProgram
abbrev RationalNetworkBasicLPCompactCupGapProgram.Compact := prodBitEncoding OccurrencePart_rationalNetworkBasicLPCompactCupGapProgram MarginalPart_rationalNetworkBasicLPCompactCupGapProgram
open RationalNetworkBasicLPCompactCupGapProgram
abbrev Source_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding QLL_rationalNetworkBasicLPCompactCupGapProgram NL_rationalNetworkBasicLPCompactCupGapProgram
abbrev WithMarkers_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding Source_rationalNetworkBasicLPCompactCupGapProgram U_rationalNetworkBasicLPCompactCupGapProgram
abbrev EdgePair_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupGapProgram N_rationalNetworkBasicLPCompactCupGapProgram
abbrev EdgePairs_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding EdgePair_rationalNetworkBasicLPCompactCupGapProgram
abbrev RationalNetworkBasicLPCompactCupGapProgram.CupInput := prodBitEncoding WithMarkers_rationalNetworkBasicLPCompactCupGapProgram EdgePairs_rationalNetworkBasicLPCompactCupGapProgram
abbrev Annotation_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupGapProgram Q_rationalNetworkBasicLPCompactCupGapProgram
abbrev Annotations_rationalNetworkBasicLPCompactCupGapProgram := listBitEncoding Annotation_rationalNetworkBasicLPCompactCupGapProgram
abbrev RationalNetworkBasicLPCompactCupGapProgram.AnnotatedInput := prodBitEncoding CupInput Annotations_rationalNetworkBasicLPCompactCupGapProgram
abbrev Extra_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding AnnotatedInput U_rationalNetworkBasicLPCompactCupGapProgram
abbrev Input_rationalNetworkBasicLPCompactCupGapProgram := prodBitEncoding Compact Extra_rationalNetworkBasicLPCompactCupGapProgram

/-- Compute the cup support gap from the compact BLP input word. -/
noncomputable def rationalNetworkBasicLPCompactCupGapProgram :
    Program
      (((List Unit × List ℕ) ×
          (List Unit ×
            List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      ℚ Input_rationalNetworkBasicLPCompactCupGapProgram Q_rationalNetworkBasicLPCompactCupGapProgram := by
  let compact := projectFirst Compact Extra_rationalNetworkBasicLPCompactCupGapProgram
  let extra := projectSecond Compact Extra_rationalNetworkBasicLPCompactCupGapProgram
  let annotations :=
    rationalNetworkBLPRowAnnotationsProgram.comp compact
  exact rationalNetworkBasicLPCupGapProgram.comp
    (annotations.fanout extra)

/-- The compact cup gap program runs the cup gap program on the expanded data. -/
@[simp] theorem rationalNetworkBasicLPCompactCupGapProgram_run
    (compact : (List Unit × List ℕ) ×
      (List Unit ×
        List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))))
    (extra :
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit) :
    rationalNetworkBasicLPCompactCupGapProgram.run
      (compact, extra) =
        rationalNetworkBasicLPCupGapProgram.run
          (rationalNetworkBLPRowAnnotationsProgram.run compact,
            extra) := rfl

end SymPlGH.Bridge
