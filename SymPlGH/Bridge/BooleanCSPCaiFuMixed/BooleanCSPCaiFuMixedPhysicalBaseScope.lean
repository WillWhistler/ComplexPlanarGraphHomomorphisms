module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalScopeReadout
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalBaseLeftRank

/-!
# Original variable scope in the mixed physical CSP printer

The final physical base-left variable at source index `index` remains
at that numeric variable index after recovery, circle padding, both
whole-row permutations, and right-major edge renaming.  Any right
port paired to it therefore prints `index` in the extracted scope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For a final right vertex paired with a base variable, the corresponding right constraint of the
    canonical mixed right-major code has that variable in its scope at the reversed port. -/
theorem actualCanonicalMixedRightMajor_baseScope_of_pair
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
    (index : Fin source.val.left.length) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    let left := canonicalFinalFalseVertexEquiv Q
      [caiFuActualTernarySignature table] source family (.inl index)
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
      ∃ paddedRight : Fin padded.right.length,
        paddedRight.val = rightIndex.val ∧
        ∃ newRight : Fin finalCode.right.length,
          newRight.val = (rightPerm paddedRight).val ∧
          ∃ newRightPort : Fin (finalCode.right.get newRight).ports.length,
            newRightPort.val = (Fin.rev rightPort).val ∧
            ((caiFuReverseIncidence finalCode.toNumeric).constraints[
                newRight.val]?.map fun row =>
                row.scope[newRightPort.val]?) =
              some (some index.val) := by
  dsimp only
  intro right rightPort leftPort hpair
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let left := canonicalFinalFalseVertexEquiv Q
    [caiFuActualTernarySignature table] source family (.inl index)
  obtain ⟨paddedLeft, paddedRight, hleft, hright,
      newLeft, newRight, hnewLeft, hnewRight,
      newRightPort, hnewPort, hscope⟩ :=
    actualCanonicalMixedRightMajor_scope_of_final_pair
      Q table actual scalar hscalar htable source selected hcount
      right left rightPort leftPort hpair
  let leftIndex := Fin.cast
    (recoverClosedRawCode_rowCounts final.code
      final.plane.wellFormed final.closed
      final.plane.colorConsistent.2).1.symm
    ((labelledSideVertexEquiv final.code false) left)
  have hbase : leftIndex.val = index.val :=
    canonicalFinalLeftRowEquiv_base_val Q
      [caiFuActualTernarySignature table] source family index
  have hleftSource : paddedLeft.val = index.val := hleft.trans hbase
  have hnewLeftSource : newLeft.val = index.val :=
    hnewLeft.trans
      (actualCanonicalPaddedLeftPerm_base_val Q table actual scalar
        hscalar htable source selected hcount index paddedLeft hleftSource)
  refine ⟨paddedRight, hright, newRight, hnewRight,
    newRightPort, hnewPort, ?_⟩
  rw [← hnewLeftSource]
  exact hscope

end SymPlGH.Bridge
