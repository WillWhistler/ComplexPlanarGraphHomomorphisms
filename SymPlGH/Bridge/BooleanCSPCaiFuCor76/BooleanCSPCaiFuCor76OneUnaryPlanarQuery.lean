module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPhysicalWriter
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNumericQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PlanarFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeftRotation

/-!
# Planar fourth-root unary compiler assembly

The source-paid map and value programs are assembled here. The only
geometric dependency is the explicit leaf code's `IsPlane` proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuCor76OneUnaryPlanarQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76OneUnaryPlanarQuery

/-- All nonplanarity conditions of the physical output are already
discharged by source incidence, exact row printing, and rotation
acceptance. -/
theorem caiFuCor76OneUnaryLeafCode_valid_of_isPlane
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (scalar ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω))
    (hplane : (caiFuCor76OneUnaryLeafCode
      input.val.1 input.val.2).IsPlane) :
    RawPlanarIncidenceValid P
      (caiFuCor76NamedPowerTargetLanguage table scalar ω)
      (caiFuCor76OneUnaryRawRewrite input.val.1,
        caiFuCor76OneUnaryLeafCode input.val.1 input.val.2) := by
  let target := caiFuCor76OneUnaryLeafCode input.val.1 input.val.2
  have hzero := caiFuCor76OneUnaryLeafCode_sourceZeroLabels
    P table ω input
  exact rawPlanarIncidenceValid_of_rightMajor P
    (caiFuCor76NamedPowerTargetLanguage table scalar ω)
    (caiFuCor76OneUnaryRawRewrite input.val.1)
    (caiFuCor76OneUnaryRawRewrite_wellFormed
      table scalar ω input.val.1 input.property.wellFormed)
    target
    (caiFuCor76OneUnaryLeafCode_sourceLeftIncidence P table ω input)
    (caiFuCor76OneUnaryLeafCode_sourceRightIncidence P table ω input)
    hzero.1 hzero.2
    (caiFuCor76OneUnaryLeafCode_sourceRightMajor P table ω input)
    (caiFuCor76OneUnaryLeafCode_sourceRightPortLengths P table ω input)
    (caiFuCor76OneUnaryLeafCode_rotationAccepted P table ω input)
    hplane

/-- Erase the encoded incidence while retaining the checked numeric
source for the paid scalar recovery. -/
noncomputable def caiFuCor76OneUnarySourceCheckedProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω))
      (CheckedRawCSP (caiFuCor76TargetLanguage table ω))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76TargetLanguage table ω))
      (checkedRawCSPBitEncoding
        (caiFuCor76TargetLanguage table ω)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76TargetLanguage table ω))
  let raw := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  exact raw.certifyOutput (by
    intro input
    exact input.property.wellFormed)

/-- The checked source program keeps the underlying instance. -/
@[simp] theorem caiFuCor76OneUnarySourceCheckedProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    ((caiFuCor76OneUnarySourceCheckedProgram P table ω).run input).val =
      input.val.1 := rfl

/-- The numeric one-unary recovery program is reused on the encoded
planar source, reading only its public numeric CSP rows. -/
noncomputable def caiFuCor76OneUnaryPlanarRecoveryProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (scalar ω : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (caiFuCor76TargetLanguage table ω))
        P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (caiFuCor76TargetLanguage table ω)
  let source := projectFirst sourceEncoding P.bitEncoding
  let answer := projectSecond sourceEncoding P.bitEncoding
  let checked :=
    (caiFuCor76OneUnarySourceCheckedProgram P table ω).comp source
  exact (caiFuCor76OneUnaryRecoveryProgram
    P table scalar ω).comp (checked.fanout answer)

/-- The planar recovery program multiplies the answer by the inverse scalar to the total power. -/
@[simp] theorem caiFuCor76OneUnaryPlanarRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (scalar ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω))
    (answer : P.K) :
    (caiFuCor76OneUnaryPlanarRecoveryProgram
      P table scalar ω).run (input, answer) =
        scalar⁻¹ ^ caiFuCor76OneUnaryPowerTotal input.val.1 *
          answer := by
  simp [caiFuCor76OneUnaryPlanarRecoveryProgram]

/-- The physical numeric and typed-map printers form one total,
source-paid standard-TM2 transformation on certified planar inputs.
The target language has exactly the ternary `f` and the one named
projective unary `[scalar, scalar * ω]`. -/
noncomputable def caiFuCor76OneUnaryPlanarSourceProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (scalar ω : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76TargetLanguage table ω))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76NamedPowerTargetLanguage table scalar ω))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76TargetLanguage table ω))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76NamedPowerTargetLanguage table scalar ω)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (caiFuCor76TargetLanguage table ω))
  let code := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  let rewritten := caiFuCor76OneUnaryRawRewriteProgram.comp code
  let target := caiFuCor76PowerLeafSourceCodeProgram P table ω
  let pair := rewritten.fanout target
  exact pair.certifyOutput (by
    intro input
    have hpair : pair.run input =
        (caiFuCor76OneUnaryRawRewrite input.val.1,
          caiFuCor76OneUnaryLeafCode input.val.1 input.val.2) := by
      change (caiFuCor76OneUnaryRawRewriteProgram.run input.val.1,
        caiFuCor76OneUnaryLeafCode input.val.1 input.val.2) = _
      rw [caiFuCor76OneUnaryRawRewriteProgram_run]
    rw [hpair]
    exact caiFuCor76OneUnaryLeafCode_valid_of_isPlane
      P table scalar ω input
      (caiFuCor76OneUnaryLeafCode_sourceIsPlane P table ω input))

/-- The one-unary planar source program writes the one-unary rewrite of the instance together with
    its leaf code. -/
@[simp] theorem caiFuCor76OneUnaryPlanarSourceProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (scalar ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    ((caiFuCor76OneUnaryPlanarSourceProgram
      P table scalar ω).run input).val =
      (caiFuCor76OneUnaryRawRewrite input.val.1,
        caiFuCor76OneUnaryLeafCode input.val.1 input.val.2) := by
  change (caiFuCor76OneUnaryRawRewriteProgram.run input.val.1,
    caiFuCor76OneUnaryLeafCode input.val.1 input.val.2) = _
  rw [caiFuCor76OneUnaryRawRewriteProgram_run]

end SymPlGH.Bridge
