module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightSlot
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetOriginRowFields
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalPermutedRightRows
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedRightSlots

/-!
# Generated mixed right-row readout after physical permutation

The public mixed source's cumulative inserted row lands at the exact
selected-occurrence/witness-constraint slot of the numeric writer.
At that address, the physical and numeric rows have the same label and
ordered port count. The full scope-value comparison requires the final
physical pairing and variable permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The right slot of an occurrence is read off by the inverse of the substitution constraint
    equivalence. -/
theorem PaletteFormalBoundary.openCSPRightSlot_eq_symm
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin n => false))
    (source : RawInstance.CheckedInstance (fixedTableFamily n))
    (occ : Fin source.val.constraints.length)
    (right : diagram.toOpenCSPWitness.Constraint) :
    diagram.openCSPRightSlot source occ right =
      (openCSPSubstitutionConstraintEquiv source.val
        diagram.toOpenCSPWitness).symm (occ, right) := by
  apply (openCSPSubstitutionConstraintEquiv source.val
    diagram.toOpenCSPWitness).injective
  simp only [diagram.openCSPRightSlot_equiv,
    Equiv.apply_symm_apply]

/-- Reading the generated right constraints of the mixed physical construction. -/
theorem caiFuMixedPhysical_generatedRightReadout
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
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let numeric := (caiFuMixedRawCheckedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        actualWide.toOpenCSPWitness).val
    ∀ origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family,
      let rowIndex := canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin)
      let targetIndex := actualCanonicalFinalRightPerm Q table
        actualWide scalar hscalar htableWide source rowIndex
      let occ := Fin.cast
        (caiFuMixedForwardCopyShared_selectedCount
          P table input gadgetBound) origin.1.ordinal
      let right := (actualOriginConstraintProdEquiv Q table actualWide
        scalar hscalar htableWide host origin).2
      let target := openCSPSubstitutionConstraint selected
        actualWide.toOpenCSPWitness occ right
      let final := (eliminateForeignLabels Q []
        [caiFuActualTernarySignature table] family host).final
      let physicalRow := ((final.recoveredInput Q).val.right.get rowIndex)
      numeric.constraints[targetIndex.val]? = some target ∧
        physicalRow.label = target.label ∧
        physicalRow.ports.length = target.scope.length := by
  dsimp only
  intro origin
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
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let numeric := (caiFuMixedRawCheckedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
      actualWide.toOpenCSPWitness).val
  let rowIndex := canonicalFinalRightRowEquiv Q
    [caiFuActualTernarySignature table] source family (.inr origin)
  let targetIndex := actualCanonicalFinalRightPerm Q table
    actualWide scalar hscalar htableWide source rowIndex
  let occ := Fin.cast (caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound) origin.1.ordinal
  let right := (actualOriginConstraintProdEquiv Q table actualWide
    scalar hscalar htableWide host origin).2
  let target := openCSPSubstitutionConstraint selected
    actualWide.toOpenCSPWitness occ right
  have hslot := caiFuMixedPhysical_generatedRightSlot
    P table input gadgetBound actual scalar hscalar htable origin
  have htarget := caiFuMixedRaw_generatedRightAt P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    actualWide.toOpenCSPWitness occ right
  rw [actualWide.openCSPRightSlot_eq_symm selected occ right] at hslot
  change targetIndex.val =
    caiFuMixedOrdinaryRightCount P input.val.1 +
      ((openCSPSubstitutionConstraintEquiv selected.val
        actualWide.toOpenCSPWitness).symm (occ, right)).val at hslot
  change numeric.constraints[
    caiFuMixedOrdinaryRightCount P input.val.1 +
      ((openCSPSubstitutionConstraintEquiv selected.val
        actualWide.toOpenCSPWitness).symm (occ, right)).val]? =
      some target at htarget
  rw [← hslot] at htarget
  have hfields := actualCanonicalInserted_recovered_vs_cspFields
    Q table actualWide scalar hscalar htableWide source selected
    (caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound) origin
  exact ⟨htarget, hfields.1, hfields.2⟩

end SymPlGH.Bridge
