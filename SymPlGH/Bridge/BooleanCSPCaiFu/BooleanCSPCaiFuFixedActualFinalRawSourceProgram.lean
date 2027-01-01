module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFixedActualFinalSourceProgram
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryDependentMachine
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftPerm

/-!
# Costed raw recovery of the final actual physical source

The bound-erased guarded fold still carries a certified closed host.
Its final labelled code can therefore enter the dependent
raw-recovery machine without a source-dependent palette in the
standard-TM2 program type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The erased copy-bound certificate still proves the three
palette-independent preconditions for raw recovery. -/
theorem CaiFuActualHost.recoverable
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ} (state : CaiFuActualHost P table small) :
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

/-- The dependent raw-recovery algorithm, packaged as a
standard program with its checked polynomial output bound. -/
noncomputable def recoverClosedRawCodeOnProgram :
    Program RecoverableClosedCode RawCode
      recoverableClosedCodeEncoding rawCodeBitEncoding where
  run := recoverClosedRawCodeOn
  outputSize := recoverClosedRawCodeOn_polynomialOutputSize
  polytime := recoverClosedRawCodeOn_polytime

/-- Attach the raw-recovery certificate to the costed final labelled
source; the output bytes remain the labelled code bytes. -/
noncomputable def caiFuActualFinalRecoverableSourceProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table))
      RecoverableClosedCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table))
      recoverableClosedCodeEncoding := by
  let raw := caiFuActualFinalPhysicalSourceProgram
    P table actual scalar hscalar htable
  exact raw.certifyOutput (by
    intro input
    rw [caiFuActualFinalPhysicalSourceProgram_run]
    exact CaiFuActualHost.recoverable P table
      (caiFuActualStateAfter P table actual scalar hscalar htable
        (caiFuActualInitialHost P table small input)
        (List.replicate
          (caiFuActualForeignCount P
            (caiFuActualInitialHost P table small input).val) ())))

/-- A single fixed TM2 program prints the recovered raw physical code
from the public mixed CSP source. -/
noncomputable def caiFuActualFinalRawSourceProgram
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    Program
      (FixedLanguageRawPlanarIncidenceSource P
        (caiFuCor76MixedLanguage P table)) RawCode
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (caiFuCor76MixedLanguage P table)) rawCodeBitEncoding :=
  recoverClosedRawCodeOnProgram.comp
    (caiFuActualFinalRecoverableSourceProgram
      P table actual scalar hscalar htable)

/-- The public raw program is exactly the recovered semantic final
physical query, with no change to its vertex order, flags, or labels. -/
theorem caiFuActualFinalRawSourceProgram_exact
    (P : Presentation 2) (table : (Fin 3 → Fin 2) → P.K)
    {small : ℕ}
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right small)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input small
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table]) extended small
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
      intro ports
      change (actual.widenCaiFuCopyBound hle).sourceValue ports = _
      rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
      exact htable ports
    (caiFuActualFinalRawSourceProgram
      P table actual scalar hscalar htable).run input =
      actualCanonicalFinalRaw Q table actualWide scalar hscalar
        htableWide source := by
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
  let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
    intro ports
    change (actual.widenCaiFuCopyBound hle).sourceValue ports = _
    rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
    exact htable ports
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table]
    (caiFuActualTernaryPhysicalFamily Q table actualWide
      scalar hscalar htableWide)
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source)).final
  have hcode :
      ((caiFuActualFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input).val =
          final.code := by
    change (caiFuActualFinalPhysicalSourceProgram
      P table actual scalar hscalar htable).run input = final.code
    exact caiFuActualFinalPhysicalSourceProgram_eliminate
      P table actual scalar hscalar htable input
  let target : RecoverableClosedCode :=
    ⟨final.code, final.plane.wellFormed, final.closed,
      final.plane.colorConsistent.2⟩
  have hrecover :
      (caiFuActualFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input = target :=
    Subtype.ext hcode
  change recoverClosedRawCodeOn
      ((caiFuActualFinalRecoverableSourceProgram
        P table actual scalar hscalar htable).run input) = _
  rw [hrecover]
  rfl

end SymPlGH.Bridge
