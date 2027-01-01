module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalMixedCandidate
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryCSPPortScope

/-!
# Exact source-specific scope readout of a final physical edge

Every final physical right/left pairing is retained by recovery,
copied-circle padding, the typed whole-row permutations, and paid
right-major edge renaming.  The extracted CSP scope entry is the
numeric target left row at the reversed physical right port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- A final physical right-left pairing of the canonical mixed host reads off the scope of the
    corresponding source constraint. -/
theorem actualCanonicalMixedRightMajor_scope_of_final_pair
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
        selected.val.constraints.length) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let final := (eliminateForeignLabels Q []
      [caiFuActualTernarySignature table] family host).final
    ∀ (right : {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = true})
      (left : {vertex : Fin final.code.shape.vertexCount //
        labelledVertexSide final.code vertex = false})
      (rightPort : Fin (final.code.shape.arity right.1))
      (leftPort : Fin (final.code.shape.arity left.1)),
      final.code.shape.pairing
        (final.code.shape.portFlag right.1 rightPort) =
        final.code.shape.portFlag left.1 leftPort →
      let padded := actualCanonicalPaddedRaw Q table actual scalar
        hscalar htable source selected
      let leftPerm := actualCanonicalPaddedLeftPerm Q table actual scalar
        hscalar htable source selected hcount
      let rightPerm := actualCanonicalFinalRightPerm Q table actual
        scalar hscalar htable source
      let finalCode := actualCanonicalMixedRightMajor Q table actual
        scalar hscalar htable source selected hcount
      let rightIndex := Fin.cast
        (recoverClosedRawCode_rowCounts final.code
          final.plane.wellFormed final.closed
          final.plane.colorConsistent.2).2.symm
        ((labelledSideVertexEquiv final.code true) right)
      let leftIndex := Fin.cast
        (recoverClosedRawCode_rowCounts final.code
          final.plane.wellFormed final.closed
          final.plane.colorConsistent.2).1.symm
        ((labelledSideVertexEquiv final.code false) left)
      ∃ paddedLeft : Fin padded.left.length,
        ∃ paddedRight : Fin padded.right.length,
          paddedLeft.val = leftIndex.val ∧
          paddedRight.val = rightIndex.val ∧
          ∃ newLeft : Fin finalCode.left.length,
            ∃ newRight : Fin finalCode.right.length,
              newLeft.val = (leftPerm paddedLeft).val ∧
              newRight.val = (rightPerm paddedRight).val ∧
              ∃ newRightPort : Fin
                (finalCode.right.get newRight).ports.length,
                newRightPort.val = (Fin.rev rightPort).val ∧
                ((caiFuReverseIncidence finalCode.toNumeric).constraints[
                    newRight.val]?.map fun row =>
                    row.scope[newRightPort.val]?) =
                  some (some newLeft.val) := by
  dsimp only
  intro right left rightPort leftPort hpair
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let host := canonicalExtendedHost Q []
    [caiFuActualTernarySignature table] source
  let final := (eliminateForeignLabels Q []
    [caiFuActualTernarySignature table] family host).final
  let padded := actualCanonicalPaddedRaw Q table actual scalar
    hscalar htable source selected
  let leftPerm := actualCanonicalPaddedLeftPerm Q table actual scalar
    hscalar htable source selected hcount
  let rightPerm := actualCanonicalFinalRightPerm Q table actual
    scalar hscalar htable source
  let candidate := actualCanonicalMixedCandidate Q table actual
    scalar hscalar htable source selected hcount
  have hread := recoveredPair_scopeAfterPaddingRenumbering
    final.code final.plane.wellFormed final.closed
    final.plane.colorConsistent.2 right left rightPort leftPort hpair
    (selected.val.constraints.length * actual.gadget.shape.circles)
    leftPerm rightPerm
    (rawCodeRightMajorPermutation candidate
      (actualCanonicalMixedCandidate_rightOnce Q table actual scalar
        hscalar htable source selected hcount))
    (actualCanonicalMixedRightMajor_leftOnce Q table actual scalar
      hscalar htable source selected hcount)
  exact hread

end SymPlGH.Bridge
