module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalStageFlagTransport
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetInternalFinalScope
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetLeftStageRoster

/-!
# Actual internal gadget ports in the mixed numeric scope

An actual gadget right port with an internal left-variable mate remains
paired after all later substitutions. The recovered row therefore
prints the same occurrence and internal variable as the checked
OpenCSP writer, including a zero-arity left vertex elsewhere in the
gadget and repeated source occurrences.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- At each insertion stage, if a port of a right gadget vertex is wired to an internal left vertex
    of the gadget, then in the final code that port sits in the corresponding generated right row,
    at the same position, and its scope entry is the substitution variable of that internal vertex. -/
theorem actualCanonicalMixedRightMajor_internalScopeAtStage
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ bits, actual.sourceValue bits = scalar * table bits)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length)
    (hbase : source.val.left.length = selected.val.variableCount)
    (ordinal : Fin (foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code)) :
    let family := caiFuActualTernaryPhysicalFamily Q table actual
      scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let stage := PhysicalInsertionStage.atOrdinal Q []
      [caiFuActualTernarySignature table] family host ordinal
    ∀ (right : {vertex : PhysicalInsertionStage.GadgetVertex Q []
        [caiFuActualTernarySignature table] family stage //
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage vertex
        ).sourceLabel.1 = true})
      (port : Fin ((languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label
          (actualStageConstraintEquiv Q table actual scalar
            hscalar htable stage right))))
      (left : {vertex : Fin actual.gadget.shape.vertexCount //
        (actual.cert.labels vertex).1 = false}),
      (actual.toOpenCSPWitness).variableAt
          (actualStageConstraintEquiv Q table actual scalar
            hscalar htable stage right) port =
          Sum.inr (Sum.inl left) →
      let rightOrigin : CanonicalTrueInsertedOrigin Q
          [caiFuActualTernarySignature table] source family :=
        ⟨PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family stage right.1,
          right.2⟩
      let roster := actualOriginConstraintProdEquiv Q table actual
        scalar hscalar htable host
      let finalCode := actualCanonicalMixedRightMajor Q table actual
        scalar hscalar htable source selected hcount
      ∃ newRight : Fin finalCode.right.length,
        newRight.val =
          Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source) +
            (actual.openCSPRightSlot selected
              (Fin.cast hcount ordinal) (roster rightOrigin).2).val ∧
        ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
          newPort.val = port.val ∧
          ((caiFuReverseIncidence finalCode.toNumeric).constraints[
              newRight.val]?.map fun row => row.scope[newPort.val]?) =
            some (some (openCSPSubstitutionVariable selected
              actual.toOpenCSPWitness (Fin.cast hcount ordinal)
              (Sum.inr (Sum.inl left))).val) := by
  dsimp only
  intro right port left hscope
  let family := caiFuActualTernaryPhysicalFamily Q table actual
    scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let stage := PhysicalInsertionStage.atOrdinal Q []
    [caiFuActualTernarySignature table] family host ordinal
  let rightOrigin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family :=
    ⟨PhysicalInsertionStage.toOrigin Q []
      [caiFuActualTernarySignature table] family stage right.1,
      right.2⟩
  let leftOrigin := actualStageLeftOrigin Q table actual scalar
    hscalar htable host ordinal left
  let physicalRightPort := Fin.rev (Fin.cast
    (actualStage_constraint_sourceArity Q table actual scalar
      hscalar htable stage right).symm port)
  obtain ⟨localLeftPort, hfinalPair⟩ :=
    actualStage_internalScope_finalPairing Q table actual scalar
      hscalar htable stage right port left hscope
  let leftStage := (actualStageVertexEquiv Q table actual scalar
    hscalar htable stage).symm left.1
  let physicalLeftPort : Fin leftOrigin.1.sourceArity :=
    Fin.cast (by simpa [leftOrigin, actualStageLeftOrigin, leftStage] using
      (actualStage_sourceArity Q table actual scalar hscalar
        htable stage leftStage).symm) localLeftPort
  let rightPort : Fin ((eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final.code.shape.arity
        (canonicalFinalTrueVertexEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr rightOrigin)).1) :=
    Fin.cast rightOrigin.1.finalVertex_arity.symm physicalRightPort
  let leftPort : Fin ((eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final.code.shape.arity
        (canonicalFinalFalseVertexEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr leftOrigin)).1) :=
    Fin.cast leftOrigin.1.finalVertex_arity.symm physicalLeftPort
  have hpair :
      let final := (eliminateForeignLabels Q []
        [caiFuActualTernarySignature table] family host).final
      let rightVertex := canonicalFinalTrueVertexEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr rightOrigin)
      let leftVertex := canonicalFinalFalseVertexEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr leftOrigin)
      final.code.shape.pairing
        (final.code.shape.portFlag rightVertex.1 rightPort) =
        final.code.shape.portFlag leftVertex.1 leftPort := by
    dsimp only
    rw [actualCanonicalTrueInserted_finalFlag Q table actual
      scalar hscalar htable source rightOrigin physicalRightPort]
    rw [actualCanonicalFalseInserted_finalFlag Q table actual
      scalar hscalar htable source leftOrigin physicalLeftPort]
    exact hfinalPair
  obtain ⟨newRight, hrow, newPort, hport, hscopePhysical⟩ :=
    actualCanonicalMixedRightMajor_generatedInsertedScope
      Q table actual scalar hscalar htable source selected hcount
      hbase rightOrigin leftOrigin rightPort leftPort hpair
  have hleftRoster := actualStage_leftOrigin_roster
    Q table actual scalar hscalar htable host ordinal left
  have hleftOcc : (actualOriginLeftEquiv Q table actual scalar
      hscalar htable host leftOrigin).1 = ordinal :=
    congrArg Prod.fst hleftRoster
  have hleftVertex : (actualOriginLeftEquiv Q table actual scalar
      hscalar htable host leftOrigin).2 = left :=
    congrArg Prod.snd hleftRoster
  have hordinal : rightOrigin.1.ordinal = ordinal := by
    apply Fin.ext
    exact PhysicalInsertionStage.toOrigin_depth Q []
      [caiFuActualTernarySignature table] family stage right.1
  refine ⟨newRight, ?_, newPort, ?_, ?_⟩
  · simpa only [hordinal] using hrow
  · rw [hport]
    have hsource := actualStage_constraint_sourceArity Q table actual
      scalar hscalar htable stage right
    have hfinal := rightOrigin.1.finalVertex_arity
    change rightOrigin.1.sourceArity =
      (languageOfList Q.palette.right).arity
        (actual.toOpenCSPWitness.label
          (actualStageConstraintEquiv Q table actual scalar
            hscalar htable stage right)) at hsource
    change (eliminateForeignLabels Q []
        [caiFuActualTernarySignature table] family host
        ).final.code.shape.arity
        (canonicalFinalTrueVertexEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr rightOrigin)).1 = rightOrigin.1.sourceArity at hfinal
    have hsame : rightOrigin.1.sourceArity =
        (PhysicalInsertionStage.toOrigin Q []
          [caiFuActualTernarySignature table] family stage right.1
          ).sourceArity := rfl
    have hcast : rightPort.val = physicalRightPort.val := rfl
    have hinner : physicalRightPort.val =
        rightOrigin.1.sourceArity - (port.val + 1) := by
      simpa only [physicalRightPort, Fin.val_cast] using
        (Fin.val_rev (Fin.cast
          (actualStage_constraint_sourceArity Q table actual scalar
            hscalar htable stage right).symm port))
    rw [Fin.val_rev, hcast, hinner]
    rw [hfinal]
    have hle : port.val + 1 ≤ rightOrigin.1.sourceArity := by
      rw [hsource]
      exact Nat.succ_le_of_lt port.isLt
    omega
  · rw [hleftOcc, hleftVertex] at hscopePhysical
    simpa only [hordinal] using hscopePhysical

end SymPlGH.Bridge
