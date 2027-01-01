module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityPhysicalCappedSourceProgram
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Statement.DisjointUnionMachine

/-!
# Reinterpret the paid equality scan as a certified planar source

The numeric TM2 prints exactly the complete physical `RawCode` on
every certified input. The dependent edge bounds and planar
incidence proof add no output bits; exact encoding transport reuses
the same standard TM2 and its polynomial output bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev BooleanCSPRightEqualityCertifiedSourceProgram.SourceBits (P : Presentation 2)
    (L : WeightedLanguage P.K 2) :=
  fixedLanguageRawPlanarIncidenceSourceBitEncoding P L
open BooleanCSPRightEqualityCertifiedSourceProgram

noncomputable abbrev BooleanCSPRightEqualityCertifiedSourceProgram.OutputBits (P : Presentation 2)
    (L : WeightedLanguage P.K 2) :=
  prodBitEncoding (SourceBits P L) natBitEncoding

/-- The certified all-occurrence result, retaining the exact
distinct-fusion count. -/
noncomputable def rightEqualityPhysicalCertifiedResult
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    FixedLanguageRawPlanarIncidenceSource P L × ℕ :=
  rightEqualityPhysicalTrace P L data hplane (input, 0)
    (List.replicate input.val.1.constraints.length ())

set_option maxRecDepth 2048 in
/-- The paid numeric output bytes are exactly those of the
proof-carrying final physical source and its count. -/
theorem rightEqualityPhysicalCertifiedResult_encode
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    rightEqualityPhysicalFoldStateBitEncoding.encode
        ((rightEqualityPhysicalSourceProgram P L data).run input) =
      (OutputBits P L).encode
        (rightEqualityPhysicalCertifiedResult P L data hplane input) := by
  rw [rightEqualityPhysicalSourceProgram_exact P L data hplane input]
  let result := rightEqualityPhysicalCertifiedResult P L data hplane input
  change (prodBitEncoding
      (prodBitEncoding RawInstance.complexityBitEncoding numericCodeBitEncoding)
      natBitEncoding).encode
        ((result.1.val.1, result.1.val.2.toNumeric), result.2) =
    (prodBitEncoding
      (prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding)
      natBitEncoding).encode
        ((result.1.val.1, result.1.val.2), result.2)
  simp only [prodBitEncoding_encode]
  rw [← rawCode_toNumeric_encode result.1.val.2]
  rfl

/-- The exact same standard TM2 prints the proof-erased certified
source and count. This transport cannot certify arbitrary malformed
numeric outputs; its domain is the complete checked source. -/
noncomputable def rightEqualityPhysicalCertifiedSourceProgram
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L) :
    Program (FixedLanguageRawPlanarIncidenceSource P L)
      (FixedLanguageRawPlanarIncidenceSource P L × ℕ)
      (SourceBits P L) (OutputBits P L) := by
  let raw := rightEqualityPhysicalSourceProgram P L data
  exact Program.ofPolytime (SourceBits P L) (OutputBits P L)
    (rightEqualityPhysicalCertifiedResult P L data hplane)
    (PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := raw.run)
      (function := rightEqualityPhysicalCertifiedResult P L data hplane)
      (fun _ => rfl)
      (rightEqualityPhysicalCertifiedResult_encode P L data hplane)
      raw.polytime)

/-- The certified source program computes the certified physical source. -/
@[simp] theorem rightEqualityPhysicalCertifiedSourceProgram_run
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    (rightEqualityPhysicalCertifiedSourceProgram
      P L data hplane).run input =
        rightEqualityPhysicalCertifiedResult P L data hplane input :=
  rfl

/-- The certified output has no temporary equality row. -/
theorem rightEqualityPhysicalCertifiedSourceProgram_complete
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let result := (rightEqualityPhysicalCertifiedSourceProgram
      P L data hplane).run input
    rightEqualityFirstRawIndex data.label.val result.1.val.1 =
      result.1.val.1.constraints.length := by
  rw [rightEqualityPhysicalCertifiedSourceProgram_run]
  exact (rightEqualityPhysicalTrace_sourceComplete P L data hplane input).2

/-- The certified final source has exactly the familiar isolate
factor: each distinct-endpoint equality deletion contributes two,
while a self-equality deletion contributes one. -/
theorem rightEqualityPhysicalCertifiedSourceProgram_value
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    let result := (rightEqualityPhysicalCertifiedSourceProgram
      P L data hplane).run input
    fixedLanguageRawPlanarIncidenceCSPValue P L result.1 =
      (2 : P.K) ^ result.2 *
        fixedLanguageRawPlanarIncidenceCSPValue P L input := by
  rw [rightEqualityPhysicalCertifiedSourceProgram_run]
  have hpair := (rightEqualityPhysicalTrace_sourceComplete
    P L data hplane input).1
  have hcode := congrArg Prod.fst hpair
  have hcount := congrArg Prod.snd hpair
  change (rightEqualityPhysicalCertifiedResult P L data hplane input).1.val.1 =
    ((rightEqualitySourceCountProgram L data).run input.val.1).1 at hcode
  change (rightEqualityPhysicalCertifiedResult P L data hplane input).2 =
    ((rightEqualitySourceCountProgram L data).run input.val.1).2 at hcount
  obtain ⟨hwell, hvalue⟩ := rightEqualitySourceCountProgram_value
    L data input.val.1 input.property.wellFormed
  change
    ((rightEqualityPhysicalCertifiedResult P L data hplane input).1.val.1.denoteWeighted
      L (rightEqualityPhysicalCertifiedResult P L data hplane input).1.property.wellFormed).partitionFunction =
      (2 : P.K) ^ (rightEqualityPhysicalCertifiedResult P L data hplane input).2 *
        (input.val.1.denoteWeighted L input.property.wellFormed).partitionFunction
  simpa only [hcode, hcount] using hvalue

/-- The paid correction exponent is at most the original number of
right rows, so the fixed-field recovery program can use that encoded
row word to pay for its exponentiation. -/
theorem rightEqualityPhysicalCertifiedSourceProgram_count_le
    (P : Presentation 2) (L : WeightedLanguage P.K 2)
    (data : RightEqualityLiteralData L)
    (hplane : RightEqualityPlaneSurgery P L)
    (input : FixedLanguageRawPlanarIncidenceSource P L) :
    ((rightEqualityPhysicalCertifiedSourceProgram P L data hplane).run
      input).2 ≤ input.val.1.constraints.length := by
  rw [rightEqualityPhysicalCertifiedSourceProgram_run]
  have hpair := (rightEqualityPhysicalTrace_sourceComplete
    P L data hplane input).1
  have hcount := congrArg Prod.snd hpair
  have hstruct := (rightEqualityCountTrace_structural
    data.label.val (input.val.1, 0)
      (List.replicate input.val.1.constraints.length ())).2.2.2
  rw [rightEqualitySourceCountProgram_exact L data input.val.1
    input.property.wellFormed] at hcount
  change (rightEqualityPhysicalCertifiedResult P L data hplane input).2 =
    (rightEqualityCountTrace data.label.val (input.val.1, 0)
      (List.replicate input.val.1.constraints.length ())).2 at hcount
  rw [hcount]
  simpa using hstruct

end SymPlGH.Bridge
