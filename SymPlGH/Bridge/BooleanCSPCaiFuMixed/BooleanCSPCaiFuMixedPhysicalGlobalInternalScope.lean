module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalActualInternalScope
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualGadgetInversePortFlag
/-!
# Internal scopes for every cumulative inserted right origin

The stage-local internal-port theorem applies to every final inserted
right vertex through the inverse cumulative roster. The exact witness
constraint and ordered port are transported with the inverse vertex;
the resulting row and variable indices are the global occurrence-major
ones used by the checked OpenCSP writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

private theorem openWitness_variableAt_cast
    {F : Type*} [Field F] {d : ℕ}
    {L : WeightedLanguage F d}
    (W : OpenCSPWitness L 3)
    {first second : W.Constraint} (h : first = second)
    (port : Fin (L.arity (W.label second))) :
    W.variableAt first
      (Fin.cast (congrArg (fun constraint =>
        L.arity (W.label constraint)) h).symm port) =
      W.variableAt second port := by
  cases h
  rfl

/-- If a port of an inserted origin is scoped to an internal left gadget vertex, then the
    corresponding row and port of the final right-major code read the substituted variable of that
    internal vertex. -/
theorem actualCanonicalMixedRightMajor_internalScopeAtOrigin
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
    (origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable))
    (port : Fin ((languageOfList Q.palette.right).arity
      ((actual.toOpenCSPWitness).label
        (actualOriginConstraintProdEquiv Q table actual scalar
          hscalar htable
          (canonicalExtendedHost Q []
            [caiFuActualTernarySignature table] source)
          origin).2)))
    (left : {vertex : Fin actual.gadget.shape.vertexCount //
      (actual.cert.labels vertex).1 = false})
    (hscope : (actual.toOpenCSPWitness).variableAt
      (actualOriginConstraintProdEquiv Q table actual scalar
        hscalar htable
        (canonicalExtendedHost Q []
          [caiFuActualTernarySignature table] source)
        origin).2 port = Sum.inr (Sum.inl left)) :
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let roster := actualOriginConstraintProdEquiv Q table actual
      scalar hscalar htable host
    let occ := Fin.cast hcount origin.1.ordinal
    let finalCode := actualCanonicalMixedRightMajor Q table actual
      scalar hscalar htable source selected hcount
    ∃ newRight : Fin finalCode.right.length,
      newRight.val =
        Fintype.card (CanonicalBaseRightIndex Q
          [caiFuActualTernarySignature table] source) +
          (actual.openCSPRightSlot selected occ
            (roster origin).2).val ∧
      ∃ newPort : Fin (finalCode.right.get newRight).ports.length,
        newPort.val = port.val ∧
        ((caiFuReverseIncidence finalCode.toNumeric).constraints[
            newRight.val]?.map fun row => row.scope[newPort.val]?) =
          some (some (openCSPSubstitutionVariable selected
            actual.toOpenCSPWitness occ
            (Sum.inr (Sum.inl left))).val) := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily Q table actual
    scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let pair := (PhysicalInsertionStage.ordinalGadgetEquiv Q []
    [caiFuActualTernarySignature table] family host).symm origin.1
  let stage := PhysicalInsertionStage.atOrdinal Q []
    [caiFuActualTernarySignature table] family host pair.1
  let right := actualOriginInverseStageRightVertex Q table actual
    scalar hscalar htable host origin
  have hconstraint := actualOriginInverseStageRightVertex_constraint
    Q table actual scalar hscalar htable host origin
  have hconstraint' :
      (actualStageConstraintEquiv Q table actual scalar hscalar
        htable stage right) =
      (actualOriginConstraintProdEquiv Q table actual scalar
        hscalar htable host origin).2 := hconstraint
  let localPort := Fin.cast
    (congrArg (fun constraint =>
      (languageOfList Q.palette.right).arity
        ((actual.toOpenCSPWitness).label constraint)) hconstraint').symm
      port
  have hlocal : (actual.toOpenCSPWitness).variableAt
      (actualStageConstraintEquiv Q table actual scalar hscalar
        htable stage right) localPort = Sum.inr (Sum.inl left) := by
    exact (openWitness_variableAt_cast actual.toOpenCSPWitness
      hconstraint' port).trans hscope
  obtain ⟨newRight, hrow, newPort, hport, hvalue⟩ :=
    actualCanonicalMixedRightMajor_internalScopeAtStage
      Q table actual scalar hscalar htable source selected hcount
      hbase pair.1 right localPort left hlocal
  have horigin :
      (⟨PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1,
        right.2⟩ : CanonicalTrueInsertedOrigin Q
          [caiFuActualTernarySignature table] source family) =
        origin := by
    apply Subtype.ext
    exact actualOriginInverseStageRightVertex_toOrigin Q table actual
      scalar hscalar htable host origin
  have hord := actualOriginInverseStage_ordinal Q table actual
    scalar hscalar htable host origin
  have hordLocal :
      (PhysicalInsertionStage.toOrigin Q []
        [caiFuActualTernarySignature table] family stage right.1
        ).ordinal = pair.1 := by
    apply Fin.ext
    exact PhysicalInsertionStage.toOrigin_depth Q []
      [caiFuActualTernarySignature table] family stage right.1
  refine ⟨newRight, ?_, newPort, ?_, ?_⟩
  · rw [← horigin]
    simpa only [hordLocal] using hrow
  · exact hport.trans rfl
  · rw [← horigin]
    simpa only [hordLocal] using hvalue

end SymPlGH.Bridge
