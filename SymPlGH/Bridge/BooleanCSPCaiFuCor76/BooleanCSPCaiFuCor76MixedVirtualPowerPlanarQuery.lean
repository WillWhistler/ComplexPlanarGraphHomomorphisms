module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerPlanarSource
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerNumericQuery

/-!
# Encoded planar selective virtual-unary power query

One standard-TM2 query removes the four temporary normalized unary
menu labels from the full mixed fixed language. It preserves every
original F row and the temporary ternary f, uses only one original
named projective unary, and corrects its projective scalar from the
source label row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

abbrev BooleanCSPCaiFuCor76MixedVirtualPowerPlanarQuery.SourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding
open BooleanCSPCaiFuCor76MixedVirtualPowerPlanarQuery

noncomputable abbrev BooleanCSPCaiFuCor76MixedVirtualPowerPlanarQuery.VirtualLanguage (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :=
  languageOfList
    (caiFuCor76MixedVirtualPresentation P table ω).palette.right

/-- Erase the encoded incidence and retain the checked numeric CSP
source for its paid answer-correction program. -/
noncomputable def caiFuCor76MixedVirtualPowerSourceCheckedProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (VirtualLanguage P table ω))
      (CheckedRawCSP (VirtualLanguage P table ω))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (VirtualLanguage P table ω))
      (checkedRawCSPBitEncoding (VirtualLanguage P table ω)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (VirtualLanguage P table ω))
  let raw := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  exact raw.certifyOutput (by
    intro input
    exact input.property.wellFormed)

/-- The checked source program keeps the underlying instance. -/
@[simp] theorem caiFuCor76MixedVirtualPowerSourceCheckedProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (VirtualLanguage P table ω)) :
    ((caiFuCor76MixedVirtualPowerSourceCheckedProgram
      P table ω).run input).val = input.val.1 := rfl

/-- Lift the numeric reciprocal-factor TM2 program to the full encoded
planar source, without reading the oracle or physical map. -/
noncomputable def caiFuCor76MixedVirtualPowerPlanarRecoveryProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (VirtualLanguage P table ω) × P.K)
      P.K
      (prodBitEncoding
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (VirtualLanguage P table ω)) P.bitEncoding)
      P.bitEncoding := by
  let sourceEncoding := fixedLanguageRawPlanarIncidenceSourceBitEncoding
    P (VirtualLanguage P table ω)
  let source := projectFirst sourceEncoding P.bitEncoding
  let answer := projectSecond sourceEncoding P.bitEncoding
  let checked :=
    (caiFuCor76MixedVirtualPowerSourceCheckedProgram
      P table ω).comp source
  exact (caiFuCor76MixedVirtualPowerRecoveryProgram
    P table ω right).comp (checked.fanout answer)

/-- The planar recovery program multiplies the answer by the inverse scalar to the total power. -/
@[simp] theorem caiFuCor76MixedVirtualPowerPlanarRecoveryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (VirtualLanguage P table ω))
    (answer : P.K) :
    (caiFuCor76MixedVirtualPowerPlanarRecoveryProgram
      P table ω right).run (input, answer) =
        right.scalar⁻¹ ^
          caiFuCor76MixedPowerTotal P.palette.right.length
            input.val.1 * answer := by
  simp [caiFuCor76MixedVirtualPowerPlanarRecoveryProgram]

/-- The paid numeric and physical RawCode printers form one certified
planar transformation on arbitrary full mixed virtual sources. -/
noncomputable def caiFuCor76MixedVirtualPowerPlanarSourceProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (VirtualLanguage P table ω))
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (VirtualLanguage P table ω))
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table)) := by
  let source := (Program.identity SourceBits).restrictInput
    (predicate := RawPlanarIncidenceValid P
      (VirtualLanguage P table ω))
  let code := (projectFirst RawInstance.complexityBitEncoding
    rawCodeBitEncoding).comp source
  let rewritten := (caiFuCor76MixedVirtualPowerRewriteProgram
    P.palette.right.length right.label.val).comp code
  let target := caiFuCor76MixedPowerLeafSourceCodeProgram
    P table ω right
  let pair := rewritten.fanout target
  exact pair.certifyOutput (by
    intro input
    have hpair : pair.run input =
        (caiFuCor76MixedVirtualPowerRewrite
          P.palette.right.length right.label.val input.val.1,
          caiFuCor76MixedPowerLeafCode P.palette.right.length
            input.val.1 input.val.2) := by
      change ((caiFuCor76MixedVirtualPowerRewriteProgram
        P.palette.right.length right.label.val).run input.val.1,
        caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2) = _
      rw [caiFuCor76MixedVirtualPowerRewriteProgram_run]
    rw [hpair]
    exact caiFuCor76MixedPowerLeafCode_valid
      P table ω right input)

/-- The planar source program writes the mixed virtual power rewrite and its leaf code. -/
@[simp] theorem caiFuCor76MixedVirtualPowerPlanarSourceProgram_run_val
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (VirtualLanguage P table ω)) :
    ((caiFuCor76MixedVirtualPowerPlanarSourceProgram
      P table ω right).run input).val =
      (caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length right.label.val input.val.1,
        caiFuCor76MixedPowerLeafCode P.palette.right.length
          input.val.1 input.val.2) := by
  change ((caiFuCor76MixedVirtualPowerRewriteProgram
    P.palette.right.length right.label.val).run input.val.1,
    caiFuCor76MixedPowerLeafCode P.palette.right.length
      input.val.1 input.val.2) = _
  rw [caiFuCor76MixedVirtualPowerRewriteProgram_run]

end SymPlGH.Bridge
