module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourcePaidTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualWordLabelledOfficial
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed physical word from an unrestricted CSP instance

The public source alone prints the unary cap, canonical identity,
and exact physical factor row. This is the raw input to the official
word query writer; terminal palette labels are handled separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The polynomial-time program sending `source` to `source.val.variableCount`. -/
noncomputable def publicRepeatedVariableCountProgram
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedInstanceInput L) ℕ
      (publicRepeatedInstanceInputBitEncoding L)
      unaryNatBitEncoding := by
  let raw : Program RawInstance ℕ
      RawInstance.complexityBitEncoding unaryNatBitEncoding := {
    run := RawInstance.variableCount
    outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := RawInstance.variableCount)
        (raw := (projectFirst unaryNatBitEncoding
          (listBitEncoding RawConstraint.bitEncoding)).outputSize)
      · intro _; rfl
      · intro _; rfl
    polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := RawInstance.serialise)
        (function := RawInstance.variableCount)
        (raw := (projectFirst unaryNatBitEncoding
          (listBitEncoding RawConstraint.bitEncoding)).polytime)
      · intro _; rfl
      · intro _; rfl }
  exact raw.restrictInput

/-- The variable count program returns the number of variables. -/
@[simp] theorem publicRepeatedVariableCountProgram_run
    {F : Type} [Field F] {d : ℕ}
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    (publicRepeatedVariableCountProgram L).run source =
      source.val.variableCount := rfl

/-- A standard TM2 emits the complete actual word source from only
the official raw CSP code and the fixed palette resources. -/
noncomputable def FixedActualCSPRoutingResources.publicRepeatedWordProgram
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity)) :
    Program (PublicRepeatedInstanceInput L)
      ((ℕ × ActualPaletteAnyWidthOperator P.palette) ×
        List (ActualPaletteAnyWidthOperator P.palette))
      (publicRepeatedInstanceInputBitEncoding L)
      (inputEncoding
        (cappedThreadStateEncoding
          (actualPaletteAnyWidthOperatorBitEncoding P.palette
            signatureEncoding))
        (actualPaletteAnyWidthOperatorBitEncoding P.palette
          signatureEncoding)) := by
  let identity := (actualPaletteAnyWidthIdentityProgramRawBacked
    P.palette signatureEncoding).comp
      (publicRepeatedVariableCountProgram L)
  let cap := R.repeatedSourceCapProgram signatureEncoding
  let row := R.publicRepeatedFactorRowProgram P signatureEncoding
  exact (cap.fanout identity).fanout row

/-- The word program builds the repeated word within the source cap. -/
@[simp] theorem FixedActualCSPRoutingResources.publicRepeatedWordProgram_run
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedWordProgram P signatureEncoding).run source =
      (((R.repeatedSourceCapProgram signatureEncoding).run source,
          (actualPaletteAnyWidthIdentityProgramRawBacked P.palette
            signatureEncoding).run source.val.variableCount),
        (R.publicRepeatedFactorRowProgram P signatureEncoding).run source) :=
  rfl

end SymPlGH.Bridge
