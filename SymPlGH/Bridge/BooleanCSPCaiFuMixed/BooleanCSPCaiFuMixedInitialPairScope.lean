module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedInitialLeftScope
public import SymPlGH.Bridge.CanonicalRecoveredRightEdge

/-!
# Initial physical pairing and the source variable scope

The direct closed shape pairs the two physical ports of the same raw
edge. Reading its original left endpoint through the checked mixed
incidence source yields the exact CSP variable at that scope entry.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem

/-- On the mixed bounded-copy source, an original closed right port
paired to an original closed left port reads exactly that left row's
CSP variable. The right and left row words are both read in their
stored order, with physical reversal inside the closed-shape flags. -/
theorem caiFuMixedInitialPair_scopeVariable
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (right : RowPort
      (caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound).val.right)
    (left : RowPort
      (caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound).val.left)
    (hpair :
      let source := caiFuMixedForwardCopySharedPlaneInput P table input
        gadgetBound
      let code := source.val
      let hleft := source.property.1.2.2.1
      let hright := source.property.1.2.2.2
      let shape := closedShape code hleft hright
      let colour : Fin shape.vertexCount → Bool :=
        fun vertex => (closedVertexLabel code vertex).1
      shape.pairing
        (shape.sidePortFlag colour true
          (canonicalTruePort code hleft hright right)) =
        shape.sidePortFlag colour false
          (canonicalFalsePort code hleft hright left)) :
    let code := (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound).val
    input.val.1.scopeOccurrenceRow[(edgeAt code.right right).val]? =
      some left.1.val := by
  dsimp only
  let source := caiFuMixedForwardCopySharedPlaneInput P table input gadgetBound
  let code := source.val
  let hleft := source.property.1.2.2.1
  let hright := source.property.1.2.2.2
  change (closedShape code hleft hright).pairing
      ((closedShape code hleft hright).sidePortFlag
        (fun vertex => (closedVertexLabel code vertex).1) true
        (canonicalTruePort code hleft hright right)) =
      (closedShape code hleft hright).sidePortFlag
        (fun vertex => (closedVertexLabel code vertex).1) false
        (canonicalFalsePort code hleft hright left) at hpair
  rw [canonicalTruePort_flag, canonicalFalsePort_flag,
    closedShape_pairing_dart] at hpair
  have h := congrArg (dartEquiv code).symm hpair
  have hedge : edgeAt code.right right = edgeAt code.left left := by
    simpa [flipDart] using congrArg Prod.fst h
  have hmem : edgeAt code.right right ∈ (code.left.get left.1).ports := by
    rw [hedge]
    exact List.get_mem _ left.2
  exact caiFuMixedForwardCopyShared_leftEdgeScope P table input
    gadgetBound left.1 (edgeAt code.right right) hmem

end SymPlGH.Bridge
