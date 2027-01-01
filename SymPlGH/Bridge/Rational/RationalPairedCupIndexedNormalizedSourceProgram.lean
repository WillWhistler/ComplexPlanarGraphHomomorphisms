module

public import SymPlGH.Bridge.Rational.RationalPairedCupPulledNormalizedSourceProgram
public import SymPlGH.Complexity.Structured.RationalIndexedSignedChainColumnsProgram

/-!
# Normalized cup source from indexed signed triangles

The physical input names one LP variable and one signed coefficient
for each triangle. This standard-TM2 program builds the repeated
variable-to-chain columns and then prints the normalized pulled-back
projection cup system and its source-relative support threshold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

abbrev Q_rationalPairedCupIndexedNormalizedSourceProgram := ratBitEncoding
abbrev QL_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding Q_rationalPairedCupIndexedNormalizedSourceProgram
abbrev QLL_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding QL_rationalPairedCupIndexedNormalizedSourceProgram
abbrev N_rationalPairedCupIndexedNormalizedSourceProgram := natBitEncoding
abbrev NL_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding N_rationalPairedCupIndexedNormalizedSourceProgram
abbrev U_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding unitBitEncoding
abbrev Basic_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupIndexedNormalizedSourceProgram QL_rationalPairedCupIndexedNormalizedSourceProgram
abbrev Source_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupIndexedNormalizedSourceProgram NL_rationalPairedCupIndexedNormalizedSourceProgram
abbrev WithMarkers_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding Source_rationalPairedCupIndexedNormalizedSourceProgram U_rationalPairedCupIndexedNormalizedSourceProgram
abbrev EdgePair_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding N_rationalPairedCupIndexedNormalizedSourceProgram N_rationalPairedCupIndexedNormalizedSourceProgram
abbrev EdgePairs_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding EdgePair_rationalPairedCupIndexedNormalizedSourceProgram
abbrev RationalPairedCupIndexedNormalizedSourceProgram.CupInput := prodBitEncoding WithMarkers_rationalPairedCupIndexedNormalizedSourceProgram EdgePairs_rationalPairedCupIndexedNormalizedSourceProgram
open RationalPairedCupIndexedNormalizedSourceProgram
abbrev Annotation_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding N_rationalPairedCupIndexedNormalizedSourceProgram Q_rationalPairedCupIndexedNormalizedSourceProgram
abbrev Annotations_rationalPairedCupIndexedNormalizedSourceProgram := listBitEncoding Annotation_rationalPairedCupIndexedNormalizedSourceProgram
abbrev RationalPairedCupIndexedNormalizedSourceProgram.AnnotatedInput := prodBitEncoding CupInput Annotations_rationalPairedCupIndexedNormalizedSourceProgram
abbrev Extra_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding AnnotatedInput U_rationalPairedCupIndexedNormalizedSourceProgram
abbrev Input_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding Basic_rationalPairedCupIndexedNormalizedSourceProgram Extra_rationalPairedCupIndexedNormalizedSourceProgram
abbrev Output_rationalPairedCupIndexedNormalizedSourceProgram := prodBitEncoding QLL_rationalPairedCupIndexedNormalizedSourceProgram QL_rationalPairedCupIndexedNormalizedSourceProgram

/-- Compute the signed chain columns from triangle annotations and
print the normalized ordinary-plus-cup rational source. -/
noncomputable def rationalPairedCupIndexedNormalizedSourceProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      (List (List ℚ) × List ℚ) Input_rationalPairedCupIndexedNormalizedSourceProgram Output_rationalPairedCupIndexedNormalizedSourceProgram := by
  let basic := projectFirst Basic_rationalPairedCupIndexedNormalizedSourceProgram Extra_rationalPairedCupIndexedNormalizedSourceProgram
  let extra := projectSecond Basic_rationalPairedCupIndexedNormalizedSourceProgram Extra_rationalPairedCupIndexedNormalizedSourceProgram
  let annotated := (projectFirst AnnotatedInput U_rationalPairedCupIndexedNormalizedSourceProgram).comp extra
  let markers := (projectSecond AnnotatedInput U_rationalPairedCupIndexedNormalizedSourceProgram).comp extra
  let cupInput := (projectFirst CupInput Annotations_rationalPairedCupIndexedNormalizedSourceProgram).comp annotated
  let annotations := (projectSecond CupInput Annotations_rationalPairedCupIndexedNormalizedSourceProgram).comp
    annotated
  let columns := rationalIndexedSignedChainColumnsProgram.comp
    (annotations.fanout markers)
  exact rationalPairedCupPulledNormalizedSourceProgram.comp
    (basic.fanout ((cupInput.fanout columns).fanout markers))

/-- The indexed normalized source program computes the source system. -/
@[simp] theorem rationalPairedCupIndexedNormalizedSourceProgram_run
    (basic : List (List ℚ) × List ℚ)
    (cupInput : ((List (List ℚ) × List ℕ) × List Unit) ×
      List (ℕ × ℕ))
    (annotations : List (ℕ × ℚ))
    (markers : List Unit) :
    rationalPairedCupIndexedNormalizedSourceProgram.run
        (basic, ((cupInput, annotations), markers)) =
      rationalPairedCupPulledNormalizedSourceProgram.run
        (basic,
          ((cupInput,
            rationalIndexedSignedChainColumnsProgram.run
              (annotations, markers)), markers)) := by
  simp [rationalPairedCupIndexedNormalizedSourceProgram]

/-- Compute the exact source-relative support gap from the indexed
signed triangle input. -/
noncomputable def rationalPairedCupIndexedNormalizedGapProgram :
    Program ((List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit))
      ℚ Input_rationalPairedCupIndexedNormalizedSourceProgram Q_rationalPairedCupIndexedNormalizedSourceProgram :=
  rationalSourceGapProgram.comp
    (rationalAugmentedRowsProgram.comp
      rationalPairedCupIndexedNormalizedSourceProgram)

/-- The indexed normalized gap program computes the gap. -/
@[simp] theorem rationalPairedCupIndexedNormalizedGapProgram_run
    (input : (List (List ℚ) × List ℚ) ×
      (((((List (List ℚ) × List ℕ) × List Unit) ×
        List (ℕ × ℕ)) × List (ℕ × ℚ)) × List Unit)) :
    rationalPairedCupIndexedNormalizedGapProgram.run input =
      rationalSourceGapProgram.run
        (rationalAugmentedRowsProgram.run
          (rationalPairedCupIndexedNormalizedSourceProgram.run input)) :=
  rfl

end SymPlGH.Bridge
