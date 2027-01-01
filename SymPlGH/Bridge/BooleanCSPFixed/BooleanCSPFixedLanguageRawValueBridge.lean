module

public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageRawFinalQuery
public import SymPlGH.Bridge.Gadget.GadgetFactorFoldExactResources

/-!
# Exact value bridge for the source-wide raw copy compiler

On a checked physical numeric temporary host, the completed raw fold
has the same final graph as semantic copy elimination. Scalar-one
printed gadgets preserve its value. The temporary host's source-value
equality and zero-circle property are explicit source hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Diagram

variable (P : Presentation 2)
    (language : WeightedLanguage P.K 2)
    (resource : BooleanCSPFixedLanguageRightResource language P.palette)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K 2 arity))

private theorem closedPalettePlaneCode_ext
    {first second : ClosedPalettePlaneCode P.palette}
    (hcode : first.code = second.code) : first = second := by
  cases first with
  | mk firstCode firstPlane firstClosed =>
    cases second with
    | mk secondCode secondPlane secondClosed =>
      cases hcode
      rfl

/-- The physically printed fixed-palette host is exactly the
semantic finite-elimination host, including its circle and label
fields. -/
theorem rawNumericPositiveFinalBase_eq_semantic
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette current.code) :
    let canonical := rawInstanceRowMajorNumbering
      language code hwell numbering
    let family :=
      (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
        P (code.denoteWeighted language hwell) canonical
    (RawNumericCertifiedPositiveHost.ofSemantic P language
      code hwell numbering current hpositive).finalBase
        P language resource signatureEncoding =
      positiveFactorFoldFinal P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell) canonical) []
        family ⟨current, hpositive⟩ := by
  dsimp only
  let input := RawNumericCertifiedPositiveHost.ofSemantic P language
    code hwell numbering current hpositive
  apply closedPalettePlaneCode_ext P
  have hraw := rawNumericPositiveCopyFoldProgram_semantic
    P language resource signatureEncoding code hwell numbering
    current hpositive
  change (input.finalBase P language resource
    signatureEncoding).code = _
  rw [RawNumericCertifiedPositiveHost.finalBase,
    RawNumericCertifiedHost.baseOfZeroForeign_code]
  change ((rawNumericPositiveCopyFoldProgram P language resource
    signatureEncoding).run input).val.2.val.2 =
      (positiveFactorFoldOutput P
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []
        ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
          P (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering))
        ⟨current, hpositive⟩).1.2.code
  exact hraw

/-- Scalar-one printed copy gadgets and the exact official recovery
preserve the value of a circle-free checked temporary host. -/
theorem rawNumericPositiveOfficialQueryProgram_value
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette current.code)
    (hcircles : current.code.shape.circles = 0) :
    planarHolantTarget P
      ((rawNumericPositiveOfficialQueryProgram P language resource
        signatureEncoding).run
        (RawNumericCertifiedPositiveHost.ofSemantic P language
          code hwell numbering current hpositive)) =
      current.diagramValue := by
  let canonical := rawInstanceRowMajorNumbering
    language code hwell numbering
  let problem := code.denoteWeighted language hwell
  let family :=
    (resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted
      P problem canonical
  let positive : PositiveClosedPaletteHost P
      (booleanDirectCopySignatures problem canonical) [] :=
    ⟨current, hpositive⟩
  let final := positiveFactorFoldFinal P
    (booleanDirectCopySignatures problem canonical) [] family positive
  have hfinal := rawNumericPositiveFinalBase_eq_semantic
    P language resource signatureEncoding code hwell numbering
    current hpositive
  have hfold := positiveFactorFoldFinal_value P
    (booleanDirectCopySignatures problem canonical) [] family positive
  have hfactor := positiveFactorFoldOutput_product_one P
    (booleanDirectCopySignatures problem canonical) [] family
    ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted_unitScalar
      P problem canonical) positive
  rw [hfactor, one_mul] at hfold
  have hfinalCircles := positiveFactorFoldFinal_circles_eq P
    (booleanDirectCopySignatures problem canonical) [] family
    ((resource.ofCheckedCode language P.palette code hwell).copyFamilyPrinted_zeroCircles
      P problem canonical) positive
  have hzero : final.code.shape.circles = 0 :=
    hfinalCircles.trans hcircles
  have hrecover := final.diagramValue_eq_recoveredInput P
  rw [hzero, pow_zero, one_mul] at hrecover
  rw [rawNumericPositiveOfficialQueryProgram_run, hfinal]
  exact hrecover.symm.trans hfold.symm

/-- A physically certified temporary host whose value is the
denoted numeric CSP partition function yields a fixed-palette
official query with that same value. -/
theorem rawNumericPositiveOfficialQueryProgram_denotedValue
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (numbering : BooleanCSPIncidenceCodeOrder
      (code.denoteWeighted language hwell))
    (current : ClosedPalettePlaneCode
      (P.palette.extend
        (booleanDirectCopySignatures
          (code.denoteWeighted language hwell)
          (rawInstanceRowMajorNumbering language code hwell numbering)) []))
    (hpositive : 0 < foreignVertexCount P.palette current.code)
    (hcircles : current.code.shape.circles = 0)
    (hsource : current.diagramValue =
      (code.denoteWeighted language hwell).partitionFunction) :
    planarHolantTarget P
      ((rawNumericPositiveOfficialQueryProgram P language resource
        signatureEncoding).run
        (RawNumericCertifiedPositiveHost.ofSemantic P language
          code hwell numbering current hpositive)) =
      (code.denoteWeighted language hwell).partitionFunction := by
  exact (rawNumericPositiveOfficialQueryProgram_value P language
    resource signatureEncoding code hwell numbering current hpositive
    hcircles).trans hsource

end SymPlGH.Bridge
