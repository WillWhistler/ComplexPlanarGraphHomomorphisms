module

public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupGapProgram
public import SymPlGH.Bridge.Rational.RationalPairedCupIndexedNormalizedSourceProgram
public import SymPlGH.Complexity.Structured.RationalRowClearedCoefficientProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Cleared integer rows from compact BLP and indexed cup data

The compact network table prints the pooled rational BLP prefix.
The indexed cup source appends cup-null and mass-one rows. A checked
row-clearing program then prints one integer equality per row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

set_option maxRecDepth 2048

abbrev N_rationalNetworkBasicLPCompactCupClearedProgram := natBitEncoding
abbrev NL_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding N_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Q_rationalNetworkBasicLPCompactCupClearedProgram := ratBitEncoding
abbrev QL_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding Q_rationalNetworkBasicLPCompactCupClearedProgram
abbrev QLL_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding QL_rationalNetworkBasicLPCompactCupClearedProgram
abbrev U_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding unitBitEncoding
abbrev EndPair_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupClearedProgram N_rationalNetworkBasicLPCompactCupClearedProgram
abbrev TripleEncoding_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupClearedProgram N_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Triples_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding TripleEncoding_rationalNetworkBasicLPCompactCupClearedProgram
abbrev WireEncoding_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding EndPair_rationalNetworkBasicLPCompactCupClearedProgram Triples_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Wires_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding WireEncoding_rationalNetworkBasicLPCompactCupClearedProgram
abbrev OccurrencePart_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupClearedProgram NL_rationalNetworkBasicLPCompactCupClearedProgram
abbrev MarginalPart_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding U_rationalNetworkBasicLPCompactCupClearedProgram Wires_rationalNetworkBasicLPCompactCupClearedProgram
abbrev RationalNetworkBasicLPCompactCupClearedProgram.Compact := prodBitEncoding OccurrencePart_rationalNetworkBasicLPCompactCupClearedProgram MarginalPart_rationalNetworkBasicLPCompactCupClearedProgram
open RationalNetworkBasicLPCompactCupClearedProgram
abbrev Source_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding QLL_rationalNetworkBasicLPCompactCupClearedProgram NL_rationalNetworkBasicLPCompactCupClearedProgram
abbrev WithMarkers_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding Source_rationalNetworkBasicLPCompactCupClearedProgram U_rationalNetworkBasicLPCompactCupClearedProgram
abbrev EdgePair_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupClearedProgram N_rationalNetworkBasicLPCompactCupClearedProgram
abbrev EdgePairs_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding EdgePair_rationalNetworkBasicLPCompactCupClearedProgram
abbrev RationalNetworkBasicLPCompactCupClearedProgram.CupInput := prodBitEncoding WithMarkers_rationalNetworkBasicLPCompactCupClearedProgram EdgePairs_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Annotation_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding N_rationalNetworkBasicLPCompactCupClearedProgram Q_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Annotations_rationalNetworkBasicLPCompactCupClearedProgram := listBitEncoding Annotation_rationalNetworkBasicLPCompactCupClearedProgram
abbrev RationalNetworkBasicLPCompactCupClearedProgram.AnnotatedInput := prodBitEncoding CupInput Annotations_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Extra_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding AnnotatedInput U_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Input_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding Compact Extra_rationalNetworkBasicLPCompactCupClearedProgram
abbrev Basic_rationalNetworkBasicLPCompactCupClearedProgram := prodBitEncoding QLL_rationalNetworkBasicLPCompactCupClearedProgram QL_rationalNetworkBasicLPCompactCupClearedProgram
abbrev IntegerRow :=
  prodBitEncoding (listBitEncoding intBitEncoding) intBitEncoding
abbrev IntegerRows := listBitEncoding IntegerRow

/-- Print the complete normalized rational CBLP source from the
compact BLP table and the supplied cocycle and triangle data. -/
noncomputable def rationalNetworkBasicLPCompactCupSourceProgram :
    Program
      (((List Unit × List ℕ) ×
          (List Unit ×
            List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      (List (List ℚ) × List ℚ) Input_rationalNetworkBasicLPCompactCupClearedProgram Basic_rationalNetworkBasicLPCompactCupClearedProgram := by
  let compact := projectFirst Compact Extra_rationalNetworkBasicLPCompactCupClearedProgram
  let extra := projectSecond Compact Extra_rationalNetworkBasicLPCompactCupClearedProgram
  let annotations :=
    rationalNetworkBLPRowAnnotationsProgram.comp compact
  let basic := rationalNetworkBLPSourceProgram.comp annotations
  exact rationalPairedCupIndexedNormalizedSourceProgram.comp
    (basic.fanout extra)

/-- The compact cup source program computes the source system. -/
@[simp] theorem rationalNetworkBasicLPCompactCupSourceProgram_run
    (compact : (List Unit × List ℕ) ×
      (List Unit ×
        List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ))))
    (extra :
      ((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit) :
    rationalNetworkBasicLPCompactCupSourceProgram.run
      (compact, extra) =
        rationalPairedCupIndexedNormalizedSourceProgram.run
          (rationalNetworkBLPSourceProgram.run
            (rationalNetworkBLPRowAnnotationsProgram.run compact),
            extra) := rfl

/-- Clear every rational row of the compact normalized CBLP source
to an integer equality row. -/
noncomputable def rationalNetworkBasicLPCompactCupClearedProgram :
    Program
      (((List Unit × List ℕ) ×
          (List Unit ×
            List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      (List (List ℤ × ℤ)) Input_rationalNetworkBasicLPCompactCupClearedProgram IntegerRows :=
  rationalMatrixClearingProgram.comp
    ((zipFramedListsWithDefault QL_rationalNetworkBasicLPCompactCupClearedProgram Q_rationalNetworkBasicLPCompactCupClearedProgram 0).comp
      rationalNetworkBasicLPCompactCupSourceProgram)

/-- The compact cup cleared program computes the cleared system. -/
@[simp] theorem rationalNetworkBasicLPCompactCupClearedProgram_run
    (input :
      ((List Unit × List ℕ) ×
        (List Unit ×
          List ((ℕ × ℕ) × List ((ℕ × ℕ) × ℕ)))) ×
        (((((List (List ℚ) × List ℕ) × List Unit) ×
          List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit)) :
    rationalNetworkBasicLPCompactCupClearedProgram.run input =
      rationalMatrixClearingProgram.run
        ((zipFramedListsWithDefault QL_rationalNetworkBasicLPCompactCupClearedProgram Q_rationalNetworkBasicLPCompactCupClearedProgram 0).run
          (rationalNetworkBasicLPCompactCupSourceProgram.run input)) :=
  rfl

end SymPlGH.Bridge
