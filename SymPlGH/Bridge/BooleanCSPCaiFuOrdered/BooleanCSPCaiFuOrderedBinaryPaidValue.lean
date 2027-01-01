module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryPaidFactor

/-!
# Exact paid source value after unrestricted binary replacement

The program computes both projective and free-circle factors from
printed physical data. The resulting source-to-source identity is
unconditional under the fixed actual gadget's exact scaled table law.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

/-- One paid raw EQc query and one paid scalar factor recover the
unrestricted source value for every planar input size. -/
theorem caiFuEQcBinaryPaidSource_value
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : CaiFuEQcRawSource
      (P.palette.right ++ [caiFuBinaryCoreSignature table])) :
    caiFuEQcRawValue
        (P.palette.right ++ [caiFuBinaryCoreSignature table]) input =
      (caiFuEQcBinaryPaidFactorProgram P table actual scalar hscalar
        htable).run input *
      caiFuEQcRawValue P.palette.right
        ((caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
          hscalar htable).run input) := by
  let large := caiFuEQcBinarySharedBound P table small input
  let Q := caiFuBoundedEQcPresentation P large
  let source := caiFuEQcBinaryInitialPlaneInput P table small input
  let hle := caiFuEQcBinarySharedBound_gadget_le P table small input
  let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 2 => false) := actual.widenCaiFuEQcBound hle
  let htableWide : ∀ ports : Fin 2 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
    intro ports
    change (actual.widenCaiFuEQcBound hle).sourceValue ports = _
    rw [PaletteFormalBoundary.widenCaiFuEQcBound_sourceValue]
    exact htable ports
  let host := canonicalExtendedHost Q []
    [caiFuBinaryCoreSignature table] source
  let result := eliminateForeignLabels Q []
    [caiFuBinaryCoreSignature table]
    (caiFuBinaryCoreSubstitutionFamily Q table actualWide
      scalar hscalar htableWide) host
  have hcorrection : result.correction =
      scalar⁻¹ ^ foreignVertexCount Q.palette host.code :=
    caiFuBinaryCoreElimination_correction_pow Q table actualWide
      scalar hscalar htableWide host
  have hmarkers : foreignVertexCount Q.palette host.code =
      ((caiFuEQcBinaryInitialMarkersProgram P table small).run
        input).length := by
    rw [← caiFuEQcBinaryForeignCount_semantic P table large host,
      caiFuEQcBinaryInitialMarkersProgram_run]
    change caiFuEQcBinaryForeignCount P host.code =
      (List.replicate (caiFuEQcBinaryForeignCount P host.code) ()).length
    simp
  have hcircles : result.final.code.shape.circles =
      ((caiFuEQcBinaryFinalPhysicalSourceProgram P table actual
        scalar hscalar htable).run input).shape.circles := by
    have hcode := caiFuEQcBinaryFinalPhysicalSourceProgram_eliminate
      P table actual scalar hscalar htable input
    exact congrArg (fun code : LabelledCode (fun _ => Bool × ℕ) =>
      code.shape.circles) hcode.symm
  have hvalue := caiFuEQcBinaryFinalTypedSource_value
    P table actual scalar hscalar htable input
  calc
    (show Q.K from caiFuEQcRawValue
      (P.palette.right ++ [caiFuBinaryCoreSignature table]) input) =
        result.correction *
          ((2 : Q.K) ^ result.final.code.shape.circles *
            (show Q.K from caiFuEQcRawValue P.palette.right
              ((caiFuEQcBinaryFinalTypedSourceProgram P table actual
                scalar hscalar htable).run input))) := hvalue
    _ = (show Q.K from
          (caiFuEQcBinaryPaidFactorProgram P table actual scalar
            hscalar htable).run input) *
          (show Q.K from caiFuEQcRawValue P.palette.right
            ((caiFuEQcBinaryFinalTypedSourceProgram P table actual
              scalar hscalar htable).run input)) := by
      rw [hcorrection, hmarkers, hcircles]
      rw [caiFuEQcBinaryPaidFactorProgram_run]
      exact (mul_assoc _ _ _).symm

end SymPlGH.Bridge
