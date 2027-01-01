module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRowExact
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalRightMajorRowFields

/-!
# Generated constraints in the mixed physical printer

The right-row transport identifies the label and arity, and the
physical pairing identifies each ordered scope entry. Together they
give literal equality with the checked occurrence-major CSP writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For every inserted origin of the mixed physical construction, some right row of the final code,
    at the position given by the final row permutation, carries exactly the substituted constraint
    of that origin. -/
theorem caiFuMixedPhysical_generatedConstraintExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits) :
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
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
    let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily Q table
      actualWide scalar hscalar htableWide
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    let hcount := caiFuMixedForwardCopyShared_selectedCount
      P table input gadgetBound
    let finalCode := actualCanonicalMixedRightMajor Q table
      actualWide scalar hscalar htableWide source selected hcount
    ∀ origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family,
      let occ := Fin.cast hcount origin.1.ordinal
      let right := (actualOriginConstraintProdEquiv Q table actualWide
        scalar hscalar htableWide host origin).2
      let target := openCSPSubstitutionConstraint selected
        actualWide.toOpenCSPWitness occ right
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          (actualCanonicalFinalRightPerm Q table actualWide scalar
            hscalar htableWide source
            (canonicalFinalRightRowEquiv Q
              [caiFuActualTernarySignature table] source family
              (.inr origin))).val ∧
        (caiFuReverseIncidence finalCode.toNumeric).constraints[
          newRight.val]? = some target := by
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
      (fun _ : Fin 3 => false) := actual.widenCaiFuCopyBound hle
  let htableWide : ∀ bits,
      actualWide.sourceValue bits = scalar * table bits :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
  let family := caiFuActualTernaryPhysicalFamily Q table
    actualWide scalar hscalar htableWide
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let selected := caiFuMixedRawSelectedCode P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let finalCode := actualCanonicalMixedRightMajor Q table
    actualWide scalar hscalar htableWide source selected hcount
  let occ := Fin.cast hcount origin.1.ordinal
  let right := (actualOriginConstraintProdEquiv Q table actualWide
    scalar hscalar htableWide host origin).2
  let target := openCSPSubstitutionConstraint selected
    actualWide.toOpenCSPWitness occ right
  obtain ⟨newRight, hnewRight, hlabel, hlen⟩ :=
    actualCanonicalMixedRightMajor_generatedFields Q table actualWide
      scalar hscalar htableWide source selected hcount origin
  refine ⟨newRight, hnewRight, ?_⟩
  apply caiFuReverseConstraint_eq_of_physicalScopeAt
    finalCode newRight target hlabel hlen
  intro port
  let sourcePort : Fin ((languageOfList Q.palette.right).arity
      (actualWide.toOpenCSPWitness.label right)) :=
    ⟨port.val, by
      simpa [target, openCSPSubstitutionConstraint,
        openCSPSubstitutionScope] using port.isLt⟩
  obtain ⟨otherRight, hotherRight, otherPort, hotherPort, hscope⟩ :=
    caiFuMixedPhysical_allGeneratedScopeAtOrigin P table input
      gadgetBound actual scalar hscalar htable origin sourcePort
  have hslot := caiFuMixedPhysical_generatedRightSlot
    P table input gadgetBound actual scalar hscalar htable origin
  have hordinary := caiFuMixedForwardCopyShared_ordinaryCount
    P table input gadgetBound
  have hright : otherRight.val = newRight.val := by
    change otherRight.val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
        (actualWide.openCSPRightSlot selected occ right).val at hotherRight
    change (actualCanonicalFinalRightPerm Q table actualWide scalar
      hscalar htableWide source
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin))).val =
      caiFuMixedOrdinaryRightCount P input.val.1 +
        (actualWide.openCSPRightSlot selected occ right).val at hslot
    rw [hordinary] at hotherRight
    exact hotherRight.trans (hslot.symm.trans hnewRight.symm)
  have htarget : target.scope[port.val]? =
      some (openCSPSubstitutionVariable selected
        actualWide.toOpenCSPWitness occ
        (actualWide.toOpenCSPWitness.variableAt right sourcePort)).val := by
    have hport := sourcePort.isLt
    simp [target, openCSPSubstitutionConstraint,
      openCSPSubstitutionScope, sourcePort, hport]
  rw [hright, hotherPort] at hscope
  change ((caiFuReverseIncidence finalCode.toNumeric).constraints[
    newRight.val]?.map fun row => row.scope[port.val]?) =
      some (some (openCSPSubstitutionVariable selected
        actualWide.toOpenCSPWitness occ
        (actualWide.toOpenCSPWitness.variableAt right sourcePort)).val)
    at hscope
  have htargetVal : target.scope[port.val] =
      (openCSPSubstitutionVariable selected
        actualWide.toOpenCSPWitness occ
        (actualWide.toOpenCSPWitness.variableAt right sourcePort)).val := by
    rw [List.getElem?_eq_getElem port.isLt] at htarget
    exact Option.some.inj htarget
  rw [htargetVal]
  exact hscope

end SymPlGH.Bridge
