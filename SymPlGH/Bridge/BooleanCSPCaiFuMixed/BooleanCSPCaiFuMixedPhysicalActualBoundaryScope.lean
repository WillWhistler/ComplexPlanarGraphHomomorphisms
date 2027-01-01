module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalSelectedScope
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalStageFlagTransport
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedBoundaryFinalBaseScope

/-!
# External actual gadget ports in the mixed numeric scope

The selected actual gadget's exposed boundary port is paired in the
final physical code to the same original variable as its source
exceptional constraint port. The selected checked CSP row has exactly
the original ordered scope, so the recovered row and checked writer
print the same boundary variable number.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- At every insertion stage, if a port of an inserted right gadget vertex is scoped to boundary
    variable `boundary`, then the corresponding row and port of the final right-major code read the
    substituted variable of that boundary position. -/
theorem caiFuMixedPhysical_boundaryScopeAtStage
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
    ∀ (ordinal : Fin (foreignVertexCount Q.palette host.code)),
      let stage := PhysicalInsertionStage.atOrdinal Q []
        [caiFuActualTernarySignature table] family host ordinal
      ∀ (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
          [caiFuActualTernarySignature table] family stage //
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family stage vertex
          ).sourceLabel.1 = true})
        (port : Fin ((languageOfList Q.palette.right).arity
          ((actualWide.toOpenCSPWitness).label
            (actualStageConstraintEquiv Q table actualWide scalar
              hscalar htableWide stage right))))
        (boundary : Fin 3),
        (actualWide.toOpenCSPWitness).variableAt
            (actualStageConstraintEquiv Q table actualWide scalar
              hscalar htableWide stage right) port =
            Sum.inl boundary →
        let rightOrigin : CanonicalTrueInsertedOrigin Q
            [caiFuActualTernarySignature table] source family :=
          ⟨PhysicalInsertionStage.toOrigin Q []
            [caiFuActualTernarySignature table] family stage right.1,
            right.2⟩
        let hcount := caiFuMixedForwardCopyShared_selectedCount
          P table input gadgetBound
        let roster := actualOriginConstraintProdEquiv Q table
          actualWide scalar hscalar htableWide host
        let finalCode := actualCanonicalMixedRightMajor Q table
          actualWide scalar hscalar htableWide source selected hcount
        ∃ newRight : Fin finalCode.right.length,
          newRight.val =
            Fintype.card (CanonicalBaseRightIndex Q
              [caiFuActualTernarySignature table] source) +
              (actualWide.openCSPRightSlot selected
                (Fin.cast hcount ordinal)
                (roster rightOrigin).2).val ∧
          ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
            newPort.val = port.val ∧
            ((caiFuReverseIncidence finalCode.toNumeric).constraints[
                newRight.val]?.map fun row => row.scope[newPort.val]?) =
              some (some (openCSPSubstitutionVariable selected
                actualWide.toOpenCSPWitness (Fin.cast hcount ordinal)
                (Sum.inl boundary)).val) := by
  dsimp only
  intro ordinal right port boundary hboundary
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
  let stage := PhysicalInsertionStage.atOrdinal Q []
    [caiFuActualTernarySignature table] family host ordinal
  let rightOrigin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family :=
    ⟨PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage right.1,
      right.2⟩
  let hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  let index := rightOrigin.1.canonicalSourceRightIndex Q
    [caiFuActualTernarySignature table] source family
  obtain ⟨sourcePort, hsourcePort, occurrence, hoccurrence,
      scopePort, hscopePort, hscopeValue, oldPort, hfinalPair⟩ :=
    caiFuMixedShared_boundaryScope_finalBaseVariable
      P table input gadgetBound actual scalar hscalar htable
      stage right port boundary hboundary
  let sourceRightPort : RowPort source.val.right := ⟨index, sourcePort⟩
  let hleft := source.property.1.2.2.1
  let leftSource := (sidePortEquiv source.val.left hleft).symm
    (edgeAt source.val.right sourceRightPort)
  let physicalRightPort := Fin.rev (Fin.cast
    (actualStage_constraint_sourceArity Q table actualWide scalar
      hscalar htableWide stage right).symm port)
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let old := (canonicalBaseLeftVertexEquiv Q
    [caiFuActualTernarySignature table] source leftSource.1).1
  let rightPort : Fin (final.code.shape.arity
      (canonicalFinalTrueVertexEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr rightOrigin)).1) :=
    Fin.cast rightOrigin.1.finalVertex_arity.symm physicalRightPort
  let leftPort : Fin (final.code.shape.arity
      (canonicalFinalFalseVertexEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl leftSource.1)).1) :=
    Fin.cast (eliminateForeignLabelsBaseVertex_arity Q []
      [caiFuActualTernarySignature table] family host old).symm oldPort
  have hreverse : final.code.shape.pairing
      (rightOrigin.1.finalFlag Q []
        [caiFuActualTernarySignature table] physicalRightPort) =
      final.code.shape.portFlag
        (eliminateForeignLabelsBaseVertex Q []
          [caiFuActualTernarySignature table] family host old)
        leftPort := by
    have h := congrArg final.code.shape.pairing hfinalPair
    rw [final.plane.wellFormed.pairing_involutive] at h
    exact h.symm
  have hpair : final.code.shape.pairing
      (final.code.shape.portFlag
        (canonicalFinalTrueVertexEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr rightOrigin)).1 rightPort) =
      final.code.shape.portFlag
        (canonicalFinalFalseVertexEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inl leftSource.1)).1 leftPort := by
    rw [actualCanonicalTrueInserted_finalFlag Q table actualWide
      scalar hscalar htableWide source rightOrigin physicalRightPort]
    rw [actualCanonicalBaseLeft_finalFlag Q table actualWide
      scalar hscalar htableWide source leftSource.1 oldPort]
    exact hreverse
  obtain ⟨newRight, hrow, newPort, hport, hscopePhysical⟩ :=
    actualCanonicalMixedRightMajor_generatedBaseScope
      Q table actualWide scalar hscalar htableWide source selected
      hcount rightOrigin leftSource.1 rightPort leftPort hpair
  have hord : rightOrigin.1.ordinal = ordinal := by
    apply Fin.ext
    exact PhysicalInsertionStage.toOrigin_depth Q []
      [caiFuActualTernarySignature table] family stage right.1
  refine ⟨newRight, ?_, newPort, ?_, ?_⟩
  · simpa only [hord] using hrow
  · rw [hport]
    have hsource := actualStage_constraint_sourceArity Q table
      actualWide scalar hscalar htableWide stage right
    have hfinal := rightOrigin.1.finalVertex_arity
    change rightOrigin.1.sourceArity =
      (languageOfList Q.palette.right).arity
        (actualWide.toOpenCSPWitness.label
          (actualStageConstraintEquiv Q table actualWide scalar
            hscalar htableWide stage right)) at hsource
    change final.code.shape.arity
      (canonicalFinalTrueVertexEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr rightOrigin)).1 = rightOrigin.1.sourceArity at hfinal
    have hcast : rightPort.val = physicalRightPort.val := rfl
    have hinner : physicalRightPort.val =
        rightOrigin.1.sourceArity - (port.val + 1) := by
      simpa only [physicalRightPort, Fin.val_cast] using
        (Fin.val_rev (Fin.cast
          (actualStage_constraint_sourceArity Q table actualWide
            scalar hscalar htableWide stage right).symm port))
    rw [Fin.val_rev, hcast, hinner, hfinal]
    have hle : port.val + 1 ≤ rightOrigin.1.sourceArity := by
      rw [hsource]
      exact Nat.succ_le_of_lt port.isLt
    omega
  · have hrows : source.val.right.length =
        input.val.1.constraints.length := by
      have hlabels : source.val.right.map Row.label =
          input.val.1.constraints.map RawConstraint.label := by
        simpa only [source,
          caiFuMixedForwardCopySharedPlaneInput_val] using
            caiFuMixedForwardCopy_rightLabels P table input
      have h := congrArg List.length hlabels
      simpa only [List.length_map] using h
    have hoccurrenceEq : occurrence = Fin.cast hrows index := by
      apply Fin.ext
      exact hoccurrence
    have hsourceOptional :
        (input.val.1.constraints.get
          (Fin.cast hrows index)).scope[boundary.val]? =
          some leftSource.1.val := by
      rw [← hoccurrenceEq, ← hscopePort]
      rw [List.getElem?_eq_getElem scopePort.isLt]
      simpa only [List.get_eq_getElem] using
        congrArg some hscopeValue
    have hwriter := caiFuMixedPhysical_boundaryWriterVariable
      P table input gadgetBound actual scalar hscalar htable
      rightOrigin boundary
    have hwriter' :
        (input.val.1.constraints.get (Fin.cast hrows index)
          ).scope[boundary.val]? =
        some ((openCSPSubstitutionVariable selected
          actualWide.toOpenCSPWitness
          (Fin.cast hcount rightOrigin.1.ordinal)
          (Sum.inl boundary)).val) := hwriter
    rw [hsourceOptional] at hwriter'
    have hvalue :
        (openCSPSubstitutionVariable selected
          actualWide.toOpenCSPWitness
          (Fin.cast hcount ordinal) (Sum.inl boundary)).val =
          leftSource.1.val := by
      have h := Option.some.inj hwriter'.symm
      simpa only [hord] using h
    change ((caiFuReverseIncidence
      (actualCanonicalMixedRightMajor Q table actualWide scalar
        hscalar htableWide source selected hcount).toNumeric
      ).constraints[newRight.val]?.map fun row =>
        row.scope[newPort.val]?) =
      some (some (openCSPSubstitutionVariable selected
        actualWide.toOpenCSPWitness (Fin.cast hcount ordinal)
        (Sum.inl boundary)).val)
    rw [hvalue]
    exact hscopePhysical

end SymPlGH.Bridge
