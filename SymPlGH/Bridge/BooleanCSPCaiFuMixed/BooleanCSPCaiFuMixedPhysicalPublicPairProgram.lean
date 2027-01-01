module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualFinalRawSourceProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalCountProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualWidenedOpenWitness
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPaidGeometry
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalRightMajorProgram

/-!
# Public source-paid physical mixed CSP and geometry

The fixed actual gadget runs on the public mixed planar CSP source.
The source program prints the final raw code, the three unary sizes,
and then applies the fixed circle-padding, row-order, right-major and
reverse-incidence machines. The output is the exact semantic physical
candidate pair.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

noncomputable abbrev BooleanCSPCaiFuMixedPhysicalPublicPairProgram.SourceBits
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :=
  fixedLanguageRawPlanarIncidenceSourceBitEncoding P
    (caiFuCor76MixedLanguage P table)
open BooleanCSPCaiFuMixedPhysicalPublicPairProgram

/-- Costed physical source-to-target pair for one fixed actual
ternary gadget, independent of the source-dependent copy bound. -/
noncomputable def caiFuMixedPhysicalPublicPairProgram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      (RawInstance × NumericCode)
      (SourceBits P table)
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding) := by
  let raw := caiFuActualFinalRawSourceProgram
    P table actual scalar hscalar htable
  let numeric := physicalRawCodeToNumericProgram.comp raw
  let counts := caiFuMixedPhysicalCountsProgram P table
  let fixed := actual.widenCaiFuCopyBound (Nat.le_refl small)
  exact fixed.physicalMixedPairProgram.comp (numeric.fanout counts)

/-- The public pair program writes the public code of the mixed physical construction. -/
theorem caiFuMixedPhysicalPublicPairProgram_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input small
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
    let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          small actual scalar htable
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let hcount := caiFuMixedForwardCopyShared_selectedCount
      P table input small
    let finalCode := actualCanonicalMixedRightMajor Q table actualWide
      scalar hscalar htableWide source selected hcount
    (caiFuMixedPhysicalPublicPairProgram P table actual scalar hscalar
      htable).run input =
        (caiFuReverseIncidence finalCode.toNumeric,
          (caiFuReverseGeometry finalCode).toNumeric) := by
  dsimp only
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input small
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
  let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          small actual scalar htable
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input small
  have hraw := caiFuActualFinalRawSourceProgram_exact
    P table actual scalar hscalar htable input
  have hcounts := caiFuMixedPhysicalCountsProgram_sharedSource
    P table input small
  change (actual.widenCaiFuCopyBound
      (Nat.le_refl small)).physicalMixedPairProgram.run
        (((caiFuActualFinalRawSourceProgram P table actual scalar hscalar
          htable).run input).toNumeric,
         (caiFuMixedPhysicalCountsProgram P table).run input) = _
  rw [hraw, hcounts]
  change actualWide.physicalMixedPairProgram.run
    ((actualCanonicalFinalRaw Q table actualWide scalar hscalar
      htableWide source).toNumeric,
      ((source.val.left.length,
         Fintype.card (CanonicalBaseRightIndex Q
           [caiFuActualTernarySignature table] source)),
       foreignVertexCount Q.palette
         (canonicalExtendedHost Q []
           [caiFuActualTernarySignature table] source).code)) = _
  rw [hcount]
  exact actualCanonicalMixedPair_paid_exact Q table actualWide scalar
    hscalar htableWide source selected hcount

end SymPlGH.Bridge
