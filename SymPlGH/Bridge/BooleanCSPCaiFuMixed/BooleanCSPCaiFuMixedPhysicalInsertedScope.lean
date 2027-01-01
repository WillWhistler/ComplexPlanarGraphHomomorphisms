module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalBaseScope
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalLeftPerm

/-!
# Inserted gadget-left variable scope in the mixed physical printer

A final right port paired to an inserted gadget-left vertex prints the
same occurrence-major variable slot as the generic OpenCSP writer.
The physical origin and selected occurrence retain their exact typed
indices, including repeated source constraints.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For a final right vertex paired with an inserted left vertex, the corresponding right
    constraint of the canonical mixed right-major code has the substitution variable of that
    inserted vertex in its scope at the reversed port. -/
theorem actualCanonicalMixedRightMajor_insertedScope_of_pair
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length)
    (hbase : source.val.left.length = selected.val.variableCount)
    (origin : CanonicalFalseInsertedOrigin Q
      [caiFuActualTernarySignature table] source
      (caiFuActualTernaryPhysicalFamily Q table actual scalar
        hscalar htable)) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inr origin)
    ∀ (right : {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = true})
      (rightPort : Fin (final.code.shape.arity right.1))
      (leftPort : Fin (final.code.shape.arity left.1)),
      final.code.shape.pairing
        (final.code.shape.portFlag right.1 rightPort) =
        final.code.shape.portFlag left.1 leftPort →
      let rightIndex := Fin.cast
        (recoverClosedRawCode_rowCounts final.code
          final.plane.wellFormed final.closed
          final.plane.colorConsistent.2).2.symm
        ((labelledSideVertexEquiv final.code true) right)
      let padded := actualCanonicalPaddedRaw Q table actual scalar
        hscalar htable source selected
      let rightPerm := actualCanonicalFinalRightPerm Q table actual
        scalar hscalar htable source
      let finalCode := actualCanonicalMixedRightMajor Q table actual
        scalar hscalar htable source selected hcount
      let roster := actualOriginLeftEquiv Q table actual scalar hscalar
        htable host
      let occ : Fin selected.val.constraints.length :=
        Fin.cast hcount (roster origin).1
      ∃ paddedRight : Fin padded.right.length,
        paddedRight.val = rightIndex.val ∧
        ∃ newRight : Fin finalCode.right.length,
          newRight.val = (rightPerm paddedRight).val ∧
          ∃ newRightPort : Fin (finalCode.right.get newRight).ports.length,
            newRightPort.val = (Fin.rev rightPort).val ∧
            ((caiFuReverseIncidence finalCode.toNumeric).constraints[
                newRight.val]?.map fun row =>
                row.scope[newRightPort.val]?) =
              some (some (openCSPSubstitutionVariable selected
                actual.toOpenCSPWitness occ
                (Sum.inr (Sum.inl (roster origin).2))).val) := by
  dsimp only
  intro right rightPort leftPort hpair
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let left := canonicalFinalFalseVertexEquiv Q
    [caiFuActualTernarySignature table] source family (.inr origin)
  obtain ⟨paddedLeft, paddedRight, hleft, hright,
      newLeft, newRight, hnewLeft, hnewRight,
      newRightPort, hnewPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_scope_of_final_pair
      Q table actual scalar hscalar htable source selected hcount
      right left rightPort leftPort hpair
  have hleftIndex :
      (Fin.cast
        (recoverClosedRawCode_rowCounts final.code
          final.plane.wellFormed final.closed
          final.plane.colorConsistent.2).1.symm
        ((labelledSideVertexEquiv final.code false) left)).val =
      (canonicalFinalLeftRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inr origin)).val := rfl
  have hsource : paddedLeft.val =
      (actualCanonicalPaddedInsertedLeftIndex Q table actual scalar
        hscalar htable source selected origin).val := by
    rw [hleft, hleftIndex]
    exact (actualCanonicalPaddedInsertedLeftIndex_val
      Q table actual scalar hscalar htable source selected origin).symm
  have hpadded : paddedLeft =
      actualCanonicalPaddedInsertedLeftIndex Q table actual scalar
        hscalar htable source selected origin := Fin.ext hsource
  have hwriter := actualCanonicalPaddedInsertedLeft_writer_val
    Q table actual scalar hscalar htable source selected hcount hbase origin
  have hnewLeftSource : newLeft.val =
      (openCSPSubstitutionVariable selected actual.toOpenCSPWitness
        (Fin.cast hcount
          (actualOriginLeftEquiv Q table actual scalar hscalar
            htable host origin).1)
        (Sum.inr (Sum.inl
          (actualOriginLeftEquiv Q table actual scalar hscalar
            htable host origin).2))).val := by
    rw [hnewLeft, hpadded]
    exact hwriter
  refine ⟨paddedRight, hright, newRight, hnewRight,
    newRightPort, hnewPort, ?_⟩
  rw [← hnewLeftSource]
  exact hscope

end SymPlGH.Bridge
