module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalRawSource
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryEvaluation

/-!
# Typed unrestricted EQc target after actual binary replacement

The final raw code is valid for the fixed right palette. Only the
semantic proof uses a source-paid finite EQc truncation. The old left
rows, including any input-dependent degrees, retain their physical
incidence and are interpreted by the unrestricted parity source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The paid final raw printer has a certified unrestricted source
type over the original finite right language. -/
theorem caiFuEQcBinaryFinalRawSourceProgram_valid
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
    CaiFuEQcRawCodeValid P.palette.right
      ((caiFuEQcBinaryFinalRawSourceProgram P table actual scalar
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
  let family := caiFuBinaryCoreSubstitutionFamily Q table actualWide
    scalar hscalar htableWide
  let final := (eliminateForeignLabels Q []
    [caiFuBinaryCoreSignature table] family
    (canonicalExtendedHost Q []
      [caiFuBinaryCoreSignature table] source)).final
  let recovered := PalettePlaneCode.recoveredPlaneInput
    Q final.code final.plane final.closed
  have hraw :
      (caiFuEQcBinaryFinalRawSourceProgram P table actual scalar
        hscalar htable).run input = recovered.val := by
    exact caiFuEQcBinaryFinalRawSourceProgram_exact
      P table actual scalar hscalar htable input
  rw [hraw]
  exact ⟨recovered.property.1.2.1,
    recovered.property.1.2.2.1,
    recovered.property.1.2.2.2,
    recovered.property.2⟩

/-- The result of uniform actual substitution is one ordinary raw
EQc source whose encoded word is exactly the paid printed RawCode. -/
noncomputable def caiFuEQcBinaryFinalTypedSourceProgram
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedEQcPalette P.palette.right small)
      (fun _ : Fin 2 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 2 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (CaiFuEQcRawSource
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (CaiFuEQcRawSource P.palette.right)
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      (caiFuEQcRawSourceBitEncoding P.palette.right) :=
  (caiFuEQcBinaryFinalRawSourceProgram P table actual scalar hscalar
    htable).certifyOutput (caiFuEQcBinaryFinalRawSourceProgram_valid
      P table actual scalar hscalar htable)

/-- The final typed source program computes the final source. -/
@[simp] theorem caiFuEQcBinaryFinalTypedSourceProgram_run_val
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
    ((caiFuEQcBinaryFinalTypedSourceProgram P table actual scalar
      hscalar htable).run input).val =
      (caiFuEQcBinaryFinalRawSourceProgram P table actual scalar
        hscalar htable).run input := rfl

end SymPlGH.Bridge
