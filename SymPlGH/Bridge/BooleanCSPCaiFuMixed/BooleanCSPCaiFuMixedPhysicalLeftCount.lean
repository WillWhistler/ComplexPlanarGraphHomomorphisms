module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftOrigins
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseLeftEquiv
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightSlot
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPlanarCSPRawGeometry

/-!
# Final left-row count of the actual repeated physical substitution

The physical final code has one left row per source variable and one
for every left vertex of every inserted actual gadget. Free gadget
circles are accounted for by a later isolated-row padding.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The copy-bound physical source has exactly one original left row
for each source CSP variable. -/
theorem caiFuMixedForwardCopyShared_sourceLeftCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ) :
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val.left.length = input.val.1.variableCount := by
  change (caiFuLeftArityRelabel (caiFuForwardIncidenceCode
    (P.extend [] [caiFuActualTernarySignature table])
    ((caiFuMixedExtendedSourceCastProgram P table).run input))).left.length =
      input.val.1.variableCount
  simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.length_map]
  rw [caiFuForwardIncidenceCode_left_length]
  rfl

/-- The final input of the canonical mixed construction has as many left vertices as the source
    plus, for each foreign vertex, the number of internal left vertices of the gadget. -/
theorem actual_canonical_final_left_count
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput (Q.extend []
      [caiFuActualTernarySignature table])) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    (final.recoveredInput Q).val.left.length =
      source.val.left.length +
        foreignVertexCount Q.palette host.code *
          Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
            (actual.cert.labels vertex).1 = false} := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  have hrows := (recoverClosedRawCode_rowCounts final.code
    final.plane.wellFormed final.closed
    final.plane.colorConsistent.2).1
  have hcount := eliminateForeignLabels_finalLeftVertexCount
    Q [] [caiFuActualTernarySignature table] family host
  have hbase := canonicalBaseLeftVertex_card Q
    [caiFuActualTernarySignature table] source
  have hinsert := actualOriginLeft_card Q table
    actual scalar hscalar htable host
  change (recoverClosedRawCode final.code final.plane.wellFormed
    final.closed final.plane.colorConsistent.2).left.length =
    source.val.left.length +
      foreignVertexCount Q.palette host.code *
        Fintype.card {vertex : Fin actual.gadget.shape.vertexCount //
          (actual.cert.labels vertex).1 = false}
  rw [hrows]
  rw [hcount, hbase, hinsert]

/-- The public mixed physical code has precisely the variable rows
expected before the generic writer adds its free-circle rows. -/
theorem caiFuMixedPhysical_finalLeftCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    (final.recoveredInput Q).val.left.length =
      input.val.1.variableCount + selected.val.constraints.length *
        Fintype.card {vertex : Fin actualWide.gadget.shape.vertexCount //
          (actualWide.cert.labels vertex).1 = false} := by
  dsimp only
  let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
  let bound := caiFuForwardCopySharedBound
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let Q := caiFuBoundedCopyPresentation P bound
  let source := caiFuMixedForwardCopySharedPlaneInput P table input
    gadgetBound
  let hle := caiFuForwardCopySharedBound_gadget_le
    (P.extend [] [caiFuActualTernarySignature table])
    extended gadgetBound
  let actualWide : PaletteFormalBoundary Q.palette
    (fun _ : Fin 3 => false) :=
      actual.widenCaiFuCopyBound hle
  let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
      caiFuMixedSharedActual_sourceValue P table input
        gadgetBound actual scalar htable
  let family := caiFuActualTernaryPhysicalFamily
    Q table actualWide scalar hscalar htableWide
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  have hcount := actual_canonical_final_left_count Q table
    actualWide scalar hscalar htableWide source
  have hsource := caiFuMixedForwardCopyShared_sourceLeftCount
    P table input gadgetBound
  have hselected := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  change (final.recoveredInput Q).val.left.length =
    input.val.1.variableCount + selected.val.constraints.length *
      Fintype.card {vertex : Fin actualWide.gadget.shape.vertexCount //
        (actualWide.cert.labels vertex).1 = false}
  calc
    (final.recoveredInput Q).val.left.length =
        source.val.left.length +
          foreignVertexCount Q.palette host.code *
            Fintype.card
              {vertex : Fin actualWide.gadget.shape.vertexCount //
                (actualWide.cert.labels vertex).1 = false} := hcount
    _ = _ := by rw [hsource, hselected]

/-- After circle padding, the physical left-row count is exactly the
generic OpenCSP numeric variable count, including isolates. -/
theorem caiFuMixedPhysical_paddedLeftCount
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let physical := ((eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final.recoveredInput Q).val
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    (actualWide.padCopiedCircles selected physical).left.length =
      (openCSPSubstitutionRawCode selected
        actualWide.toOpenCSPWitness).variableCount := by
  dsimp only
  apply PaletteFormalBoundary.padCopiedCircles_variableCount
  exact caiFuMixedPhysical_finalLeftCount P table input gadgetBound
    actual scalar hscalar htable

end SymPlGH.Bridge
