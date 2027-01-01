module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalActualBoundaryScope
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetInversePortFlag
/-!
# Boundary scopes for every cumulative inserted right origin

The inverse roster carries each inserted right vertex's occurrence,
actual constraint, and ordered port back to its selected stage.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem boundaryVariableAt_cast
    {F : Type*} [Field F] {d : ℕ} {L : WeightedLanguage F d}
    (W : OpenCSPWitness L 3) {first second : W.Constraint}
    (h : first = second)
    (port : Fin (L.arity (W.label second))) :
    W.variableAt first
      (Fin.cast (congrArg (fun c => L.arity (W.label c)) h).symm port) =
      W.variableAt second port := by
  cases h
  rfl

/-- For an inserted origin and a port whose variable is the boundary variable `boundary`, the final
    right-major code has a right row at the origin's slot whose reverse incidence scope at that
    port is the substituted variable of `boundary`. -/
theorem caiFuMixedPhysical_boundaryScopeAtOrigin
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
            hscalar htableWide host origin).2)))
      (boundary : Fin 3),
      (actualWide.toOpenCSPWitness).variableAt
        (actualOriginConstraintProdEquiv Q table actualWide scalar
          hscalar htableWide host origin).2 port =
          Sum.inl boundary →
      let occ := Fin.cast hcount origin.1.ordinal
      let roster := actualOriginConstraintProdEquiv Q table actualWide
        scalar hscalar htableWide host
      let finalCode := actualCanonicalMixedRightMajor Q table
        actualWide scalar hscalar htableWide source selected hcount
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
            (actualWide.openCSPRightSlot selected occ
              (roster origin).2).val ∧
        ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
          newPort.val = port.val ∧
          ((caiFuReverseIncidence finalCode.toNumeric).constraints[
              newRight.val]?.map fun row => row.scope[newPort.val]?) =
            some (some (openCSPSubstitutionVariable selected
              actualWide.toOpenCSPWitness occ
              (Sum.inl boundary)).val) := by
  dsimp only
  intro origin port boundary hscope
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
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  let stage := PhysicalInsertionStage.atOrdinal Q []
    [caiFuActualTernarySignature table] family host pair.1
  let right := actualOriginInverseStageRightVertex Q table actualWide
    scalar hscalar htableWide host origin
  have hconstraint :
      (actualStageConstraintEquiv Q table actualWide scalar
        hscalar htableWide stage right) =
      (actualOriginConstraintProdEquiv Q table actualWide scalar
        hscalar htableWide host origin).2 :=
    actualOriginInverseStageRightVertex_constraint Q table actualWide
      scalar hscalar htableWide host origin
  let localPort := Fin.cast
    (congrArg (fun c =>
      (languageOfList Q.palette.right).arity
        ((actualWide.toOpenCSPWitness).label c)) hconstraint).symm port
  have hlocal : (actualWide.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actualWide scalar
        hscalar htableWide stage right) localPort =
      Sum.inl boundary :=
    (boundaryVariableAt_cast actualWide.toOpenCSPWitness
      hconstraint port).trans hscope
  obtain ⟨newRight, hrow, newPort, hport, hvalue⟩ :=
    caiFuMixedPhysical_boundaryScopeAtStage P table input
      gadgetBound actual scalar hscalar htable
      pair.1 right localPort boundary hlocal
  have horigin :
      (⟨PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1,
        right.2⟩ : CanonicalTrueInsertedOrigin Q
          [caiFuActualTernarySignature table] source family) = origin := by
    apply Subtype.ext
    exact actualOriginInverseStageRightVertex_toOrigin Q table
      actualWide scalar hscalar htableWide host origin
  have hordLocal :
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1
        ).ordinal = pair.1 := by
    apply Fin.ext
    exact PhysicalInsertionStage.toOrigin_depth Q []
      [caiFuActualTernarySignature table] family stage right.1
  let localOrigin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family :=
    ⟨PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage right.1,
      right.2⟩
  have horigin' : localOrigin = origin := horigin
  let roster := actualOriginConstraintProdEquiv Q table actualWide
    scalar hscalar htableWide host
  have hord : pair.1 = origin.1.ordinal := by
    exact (actualOriginInverseStage_ordinal Q table actualWide
      scalar hscalar htableWide host origin)
  refine ⟨newRight, ?_, newPort, ?_, ?_⟩
  · change newRight.val =
      Fintype.card (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) +
      (actualWide.openCSPRightSlot selected
        (Fin.cast hcount origin.1.ordinal) (roster origin).2).val
    calc
      newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
          (actualWide.openCSPRightSlot selected
            (Fin.cast hcount pair.1) (roster localOrigin).2).val := hrow
      _ = _ := by rw [hord, horigin']
  · exact hport.trans rfl
  · change ((caiFuReverseIncidence
        (actualCanonicalMixedRightMajor Q table actualWide scalar
          hscalar htableWide source selected hcount).toNumeric
        ).constraints[newRight.val]?.map fun row =>
          row.scope[newPort.val]?) =
        some (some (openCSPSubstitutionVariable selected
          actualWide.toOpenCSPWitness
          (Fin.cast hcount origin.1.ordinal)
          (Sum.inl boundary)).val)
    rw [← hord]
    exact hvalue

end SymPlGH.Bridge
