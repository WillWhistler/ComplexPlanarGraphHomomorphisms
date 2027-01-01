module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPublicConstraints
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalPublicPairProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPlanarLift

/-!
# Public planar mixed Cai–Fu printer

The paired standard-TM2 numeric program and the exact typed geometry
have identical encodings. The physical right-major certificate then
validates the literal checked mixed CSP writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

noncomputable abbrev MixedSourceBits
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K) :=
  fixedLanguageRawPlanarIncidenceSourceBitEncoding P
    (caiFuCor76MixedLanguage P table)

/-- The public planar geometry of the mixed physical code. -/
noncomputable def caiFuMixedPhysicalPublicGeometry
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) : RawCode :=
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input small
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table]) extended small
  let actualWide := actual.widenCaiFuCopyBound hle
  let htableWide := caiFuMixedSharedActual_sourceValue P table input
    small actual scalar htable
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input small
  caiFuReverseGeometry (actualCanonicalMixedRightMajor Q table
    actualWide scalar hscalar htableWide source selected hcount)

/-- Costed typed geometry printer transported from the exact paired
numeric standard-TM2 program. -/
noncomputable def caiFuMixedPhysicalPublicGeometryProgram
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
        (caiFuCor76MixedLanguage P table)) RawCode
      (MixedSourceBits P table) rawCodeBitEncoding := by
  let pair := caiFuMixedPhysicalPublicPairProgram P table actual
    scalar hscalar htable
  let numeric := (projectSecond RawInstance.complexityBitEncoding
    numericCodeBitEncoding).comp pair
  let target := caiFuMixedPhysicalPublicGeometry P table actual
    scalar hscalar htable
  have hinput (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
      (MixedSourceBits P table).encode input =
        (MixedSourceBits P table).encode input := rfl
  have houtput (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
      numericCodeBitEncoding.encode (numeric.run input) =
        rawCodeBitEncoding.encode (target input) := by
    have hpair := caiFuMixedPhysicalPublicPairProgram_exact
      P table input actual scalar hscalar htable
    have hsecond : numeric.run input = (target input).toNumeric := by
      exact congrArg Prod.snd hpair
    rw [hsecond]
    exact rawCode_toNumeric_encode _
  exact {
    run := target
    outputSize := PolynomialOutputSize.transport_encoding
      id target hinput houtput numeric.outputSize
    polytime := PolytimeComputable.transport_encoding
      id target hinput houtput numeric.polytime }

/-- The public geometry program computes the public physical geometry. -/
@[simp] theorem caiFuMixedPhysicalPublicGeometryProgram_run
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedPhysicalPublicGeometryProgram P table actual scalar
      hscalar htable).run input =
      caiFuMixedPhysicalPublicGeometry P table actual scalar hscalar
        htable input := rfl

/-- The actual all-negative ternary gadget supplies the missing
source-paid planar printer for the checked mixed CSP substitution. -/
noncomputable def caiFuMixedPhysicalPlanarPrinter
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits) :
    CaiFuMixedPlanarPrinter P table
      (actual.widenCaiFuCopyBound (Nat.le_refl small)).toOpenCSPWitness where
  codeProgram := caiFuMixedPhysicalPublicGeometryProgram P table actual
    scalar hscalar htable
  valid := by
    intro input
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
    have hwitness := actual.widenCaiFuCopyBound_toOpenCSPWitness
      P.palette.right hle
    have hraw := caiFuMixedPhysical_publicRawExact P table input
      small actual scalar hscalar htable
    have hvalid : RawPlanarIncidenceValid P
        (languageOfList P.palette.right)
        (caiFuReverseIncidence finalCode.toNumeric,
          caiFuReverseGeometry finalCode) := by
      apply caiFuReverseIncidence_valid P finalCode
      · exact actualCanonicalMixedRightMajor_rightValid Q table actualWide
          scalar hscalar htableWide source selected hcount
      · exact actualCanonicalMixedRightMajor_leftOnce Q table actualWide
          scalar hscalar htableWide source selected hcount
      · exact actualCanonicalMixedRightMajor_rightOnce Q table actualWide
          scalar hscalar htableWide source selected hcount
      · exact actualCanonicalMixedRightMajor_rightPorts Q table actualWide
          scalar hscalar htableWide source selected hcount
      · exact actualCanonicalMixedRightMajor_isPlane Q table actualWide
          scalar hscalar htableWide source selected hcount
    have hrawFixed : caiFuReverseIncidence finalCode.toNumeric =
        (caiFuMixedRawCheckedCode P table
          ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
          (actual.widenCaiFuCopyBound
            (Nat.le_refl small)).toOpenCSPWitness).val := by
      exact hraw.trans (congrArg (fun W =>
        (caiFuMixedRawCheckedCode P table
          ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
          W).val) hwitness)
    simpa only [caiFuMixedPhysicalPublicGeometryProgram_run,
      caiFuMixedPhysicalPublicGeometry, hrawFixed] using hvalid

end SymPlGH.Bridge
