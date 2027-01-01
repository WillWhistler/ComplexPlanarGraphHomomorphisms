module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGlobalBoundaryScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGlobalInternalScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftCount

/-!
# Every generated mixed scope entry

Every ordered right port of the actual gadget names either an
external source variable or an internal gadget-left variable. The
physical recovered scope equals the checked OpenCSP writer in both
cases. Free circles contribute isolated left rows and never own a
right scope port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For every inserted origin and port, the final right-major code has a right row after the base
    rows, at the open-CSP slot of the origin, whose reverse incidence scope at that port is the
    substituted variable of the port. -/
theorem caiFuMixedPhysical_allGeneratedScopeAtOrigin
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
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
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
    ∀ (origin : CanonicalTrueInsertedOrigin Q
        [caiFuActualTernarySignature table] source family)
      (port : Fin ((languageOfList Q.palette.right).arity
        ((actualWide.toOpenCSPWitness).label
          (actualOriginConstraintProdEquiv Q table actualWide scalar
            hscalar htableWide host origin).2))),
      let occ := Fin.cast hcount origin.1.ordinal
      let right := (actualOriginConstraintProdEquiv Q table actualWide
        scalar hscalar htableWide host origin).2
      let finalCode := actualCanonicalMixedRightMajor Q table
        actualWide scalar hscalar htableWide source selected hcount
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
            (actualWide.openCSPRightSlot selected occ right).val ∧
        ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
          newPort.val = port.val ∧
          ((caiFuReverseIncidence finalCode.toNumeric).constraints[
              newRight.val]?.map fun row => row.scope[newPort.val]?) =
            some (some (openCSPSubstitutionVariable selected
              actualWide.toOpenCSPWitness occ
              (actualWide.toOpenCSPWitness.variableAt right port)).val) := by
  dsimp only
  intro origin port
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
  let right := (actualOriginConstraintProdEquiv Q table actualWide
    scalar hscalar htableWide host origin).2
  cases howner : actualWide.toOpenCSPWitness.variableAt right port with
  | inl boundary =>
      obtain ⟨newRight, hrow, newPort, hport, hscope⟩ :=
        caiFuMixedPhysical_boundaryScopeAtOrigin P table input
          gadgetBound actual scalar hscalar htable
          origin port boundary howner
      refine ⟨newRight, hrow, newPort, hport, ?_⟩
      simpa only [howner] using hscope
  | inr internal =>
      cases internal with
      | inl left =>
          have hbase : source.val.left.length =
              selected.val.variableCount := by
            simpa only [selected, caiFuMixedRawSelectedCode_val,
              caiFuMixedPlanarSourceCheckedProgram_run_val] using
                caiFuMixedForwardCopyShared_sourceLeftCount
                  P table input gadgetBound
          obtain ⟨newRight, hrow, newPort, hport, hscope⟩ :=
            actualCanonicalMixedRightMajor_internalScopeAtOrigin
              Q table actualWide scalar hscalar htableWide source
              selected hcount hbase origin port left howner
          refine ⟨newRight, hrow, newPort, hport, ?_⟩
          simpa only [howner] using hscope
      | inr circle =>
          exact False.elim
            ((actualWide.toOpenCSPWitness_variableAt_ne_circle
              right port circle) howner)

end SymPlGH.Bridge
