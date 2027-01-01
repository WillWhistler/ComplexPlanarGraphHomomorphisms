module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualFinalRawSourceProgram

/-!
# Paid raw recovery after uniform binary insertion

Every intermediate state retains a certified closed physical host at
some proof-only EQc bound. The dependent raw-recovery machine
therefore prints the final RawCode without the bound in its program type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The erased EQc-bound certificate supplies the generic physical
well-formedness, closedness and shore-pairing obligations. -/
theorem CaiFuEQcBinaryHost.recoverable
    (P : Presentation 2) (table : (Fin 2 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuEQcBinaryHost P table small) :
    state.val.shape.WellFormed ∧
      state.val.shape.boundaryCount = 0 ∧
      BipartiteEdges state.val := by
  let large := Classical.choose state.property
  have hlarge := Classical.choose_spec state.property
  let host := Classical.choose hlarge.2
  have hcode := Classical.choose_spec hlarge.2
  rw [← hcode]
  exact ⟨host.plane.wellFormed, host.closed,
    host.plane.colorConsistent.2⟩

/-- The final physical printer's output is certified for the generic
costed raw-recovery machine. -/
noncomputable def caiFuEQcBinaryFinalRecoverableSourceProgram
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
      RecoverableClosedCode
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      recoverableClosedCodeEncoding := by
  let source := caiFuEQcBinaryFinalPhysicalSourceProgram
    P table actual scalar hscalar htable
  exact source.certifyOutput (by
    intro input
    rw [caiFuEQcBinaryFinalPhysicalSourceProgram_run]
    exact CaiFuEQcBinaryHost.recoverable P table
      (caiFuEQcBinaryStateAfter P table actual scalar hscalar htable
        (caiFuEQcBinaryInitialState P table small input)
        (List.replicate
          (caiFuEQcBinaryForeignCount P
            (caiFuEQcBinaryInitialState P table small input).val) ())))

/-- A fixed standard-TM2 program prints the final recovered physical
raw code for unrestricted old EQc degrees. -/
noncomputable def caiFuEQcBinaryFinalRawSourceProgram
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
      RawCode
      (caiFuEQcRawSourceBitEncoding
        (P.palette.right ++ [caiFuBinaryCoreSignature table]))
      rawCodeBitEncoding :=
  recoverClosedRawCodeOnProgram.comp
    (caiFuEQcBinaryFinalRecoverableSourceProgram
      P table actual scalar hscalar htable)

/-- The raw printer is literally recovery of the semantic final
physical code, retaining all ordered row and port indices. -/
theorem caiFuEQcBinaryFinalRawSourceProgram_exact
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
    (caiFuEQcBinaryFinalRawSourceProgram
      P table actual scalar hscalar htable).run input =
      recoverClosedRawCodeOn
        ⟨(eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
          family (canonicalExtendedHost Q []
            [caiFuBinaryCoreSignature table] source)).final.code,
          (eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
            family (canonicalExtendedHost Q []
              [caiFuBinaryCoreSignature table] source)).final.plane.wellFormed,
          (eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
            family (canonicalExtendedHost Q []
              [caiFuBinaryCoreSignature table] source)).final.closed,
          (eliminateForeignLabels Q [] [caiFuBinaryCoreSignature table]
            family (canonicalExtendedHost Q []
              [caiFuBinaryCoreSignature table] source)).final.plane.colorConsistent.2⟩ := by
  dsimp only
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
  let final := (eliminateForeignLabels Q []
    [caiFuBinaryCoreSignature table]
    (caiFuBinaryCoreSubstitutionFamily Q table actualWide
      scalar hscalar htableWide)
    (canonicalExtendedHost Q []
      [caiFuBinaryCoreSignature table] source)).final
  have hcode :
      ((caiFuEQcBinaryFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input).val =
          final.code := by
    change (caiFuEQcBinaryFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input = final.code
    exact caiFuEQcBinaryFinalPhysicalSourceProgram_eliminate
      P table actual scalar hscalar htable input
  let target : RecoverableClosedCode :=
    ⟨final.code, final.plane.wellFormed, final.closed,
      final.plane.colorConsistent.2⟩
  have hrecover :
      (caiFuEQcBinaryFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input = target :=
    Subtype.ext hcode
  change recoverClosedRawCodeOn
      ((caiFuEQcBinaryFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input) = _
  rw [hrecover]

end SymPlGH.Bridge
