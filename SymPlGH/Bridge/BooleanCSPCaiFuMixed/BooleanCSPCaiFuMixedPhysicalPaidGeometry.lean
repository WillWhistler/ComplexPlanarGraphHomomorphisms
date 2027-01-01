module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalCirclePaddingProgram
public import SymPlGH.Bridge.Numeric.NumericRawRightMajorNormalizationProgram
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceProgram

/-!
# Paid mixed physical geometry normalization

This standard-TM2 pipeline pads free-circle variables, reorders
both shores into the generic OpenCSP writer's vertex order, and
renames each physical edge by its right-major scope position.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuMixedPhysicalPaidGeometry := unaryNatBitEncoding
abbrev Pair_booleanCSPCaiFuMixedPhysicalPaidGeometry := prodBitEncoding U_booleanCSPCaiFuMixedPhysicalPaidGeometry U_booleanCSPCaiFuMixedPhysicalPaidGeometry
abbrev BooleanCSPCaiFuMixedPhysicalPaidGeometry.Counts := prodBitEncoding Pair_booleanCSPCaiFuMixedPhysicalPaidGeometry U_booleanCSPCaiFuMixedPhysicalPaidGeometry
open BooleanCSPCaiFuMixedPhysicalPaidGeometry
abbrev Input_booleanCSPCaiFuMixedPhysicalPaidGeometry := prodBitEncoding numericCodeBitEncoding Counts

/-- Numeric physical code plus unary left base, right base and copied
occurrence counts. All three list-generating stages are paid TM2
programs. -/
noncomputable def PaletteFormalBoundary.physicalMixedGeometryProgram
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Program (NumericCode × ((ℕ × ℕ) × ℕ)) NumericCode Input_booleanCSPCaiFuMixedPhysicalPaidGeometry
      numericCodeBitEncoding := by
  let raw : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidGeometry numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Counts
  let counts : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidGeometry Counts :=
    projectSecond numericCodeBitEncoding Counts
  let occurrence : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidGeometry U_booleanCSPCaiFuMixedPhysicalPaidGeometry :=
    (projectSecond Pair_booleanCSPCaiFuMixedPhysicalPaidGeometry U_booleanCSPCaiFuMixedPhysicalPaidGeometry).comp counts
  let padded := actual.physicalCirclePaddingProgram.comp
    (raw.fanout occurrence)
  let reordered := actual.physicalMixedRowReorderProgram.comp
    (padded.fanout counts)
  exact numericRawRightMajorCodeProgram.comp reordered

/-- The physical mixed geometry program reorders the rows and writes the right-major code. -/
@[simp] theorem PaletteFormalBoundary.physicalMixedGeometryProgram_run
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (raw : NumericCode) (leftBase rightBase occurrence : ℕ) :
    actual.physicalMixedGeometryProgram.run
      (raw, ((leftBase, rightBase), occurrence)) =
    numericRawRightMajorCodeProgram.run
      (actual.physicalMixedRowReorderProgram.run
        (actual.physicalCirclePaddingProgram.run (raw, occurrence),
          ((leftBase, rightBase), occurrence))) := rfl

/-- On the actual certified source this one paid pipeline emits the
literal numeric code of the planar right-major physical candidate.
The remaining semantic bridge is the comparison to the checked
OpenCSP substitution code. -/
theorem actualCanonicalMixedRightMajor_paidGeometry_exact
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length) :
    actual.physicalMixedGeometryProgram.run
      ((actualCanonicalFinalRaw Q table actual scalar hscalar
        htable source).toNumeric,
       ((source.val.left.length,
         Fintype.card (CanonicalBaseRightIndex Q
           [caiFuActualTernarySignature table] source)),
        selected.val.constraints.length)) =
      (actualCanonicalMixedRightMajor Q table actual scalar hscalar
        htable source selected hcount).toNumeric := by
  rw [actual.physicalMixedGeometryProgram_run,
    actual.physicalCirclePaddingProgram_typed selected
      (actualCanonicalFinalRaw Q table actual scalar hscalar
        htable source)]
  change numericRawRightMajorCodeProgram.run
      (actual.physicalMixedRowReorderProgram.run
        ((actualCanonicalPaddedRaw Q table actual scalar hscalar
          htable source selected).toNumeric,
         ((source.val.left.length,
           Fintype.card (CanonicalBaseRightIndex Q
             [caiFuActualTernarySignature table] source)),
          selected.val.constraints.length))) = _
  rw [actualCanonicalMixedCandidate_paidRows_exact Q table actual scalar
    hscalar htable source selected hcount]
  exact numericRawRightMajorCodeProgram_typed _
    (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
      hscalar htable source selected hcount)

/-- The same paid geometry normalization followed by the checked
numeric reverse-incidence machine prints the extracted CSP instance
and the zero-labelled planar code in one pass. -/
noncomputable def PaletteFormalBoundary.physicalMixedPairProgram
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Program (NumericCode × ((ℕ × ℕ) × ℕ))
      (RawInstance × NumericCode) Input_booleanCSPCaiFuMixedPhysicalPaidGeometry
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding) :=
  caiFuReversePairNumericProgram.comp
    actual.physicalMixedGeometryProgram

/-- Exact output of the combined physical and reverse-incidence
numeric TM2 on the certified actual source. -/
theorem actualCanonicalMixedPair_paid_exact
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length) :
    actual.physicalMixedPairProgram.run
      ((actualCanonicalFinalRaw Q table actual scalar hscalar
        htable source).toNumeric,
       ((source.val.left.length,
         Fintype.card (CanonicalBaseRightIndex Q
           [caiFuActualTernarySignature table] source)),
        selected.val.constraints.length)) =
      (caiFuReverseIncidence
        (actualCanonicalMixedRightMajor Q table actual scalar hscalar
          htable source selected hcount).toNumeric,
       (caiFuReverseGeometry
         (actualCanonicalMixedRightMajor Q table actual scalar hscalar
           htable source selected hcount)).toNumeric) := by
  rw [PaletteFormalBoundary.physicalMixedPairProgram,
    Program.comp_run,
    actualCanonicalMixedRightMajor_paidGeometry_exact Q table actual
      scalar hscalar htable source selected hcount]
  change (caiFuReverseIncidence _, caiFuReverseNumericGeometry _) = _
  rw [caiFuReverseNumericGeometry_typed]
  rfl

end SymPlGH.Bridge
