module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZReplacementNumericEdgeReadout

/-! Equality of the paid XZZ replacement graph word and its typed
physical graph code, at every ordered edge occurrence. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity

private theorem finiteGraphCode_edge_getElem?
    {W T : Type} [Fintype W] [Fintype T]
    (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (edge : T ≃ Fin (Fintype.card T)) (occ : T) :
    (xzzFiniteGraphCode H vertex edge).edges[(edge occ).val]? =
      some ((vertex (H.src occ)).val, (vertex (H.dst occ)).val) := by
  simp only [xzzFiniteGraphCode, List.getElem?_ofFn,
    dite_eq_left (edge occ).isLt, edge.symm_apply_apply]

private theorem replacementOrdered_edge_getElem?
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (s t : ℕ)
    (occ : Σ e : (Fin m × Fin 2) ⊕ Dart (Fin m × Fin 2),
      xzzCycleCrossBlockEdges
        (XZZCapEdges (XZZFig3MainEdges s))
        (XZZCapEdges (XZZFig3MainEdges t)) e) :
    (xzzFig3ReplacementOrderedGraphCode
      (finCongr (Fintype.card_fin m).symm) R s t).edges[
        (xzzFig3ReplacementEdgeIndex
          (finCongr (Fintype.card_fin m).symm) s t occ).val]? =
      some
        ((xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            ((xzzFig3ReplacedGraph R s t).src occ)).val,
          (xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            ((xzzFig3ReplacedGraph R s t).dst occ)).val) := by
  let edge := finCongr (Fintype.card_fin m).symm
  have h := finiteGraphCode_edge_getElem?
    (xzzFig3ReplacedGraph R s t)
    (xzzFig3ReplacementVertexCardIndex edge R s t)
    (xzzFig3ReplacementEdgeCardIndex edge R s t) occ
  simpa only [xzzFig3ReplacementOrderedGraphCode,
    xzzFig3ReplacementVertexCardIndex,
    xzzFig3ReplacementEdgeCardIndex,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast] using h

private theorem replacementNumeric_eq_ordered_at_occ
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (s t : ℕ)
    (occ : Σ e : (Fin m × Fin 2) ⊕ Dart (Fin m × Fin 2),
      xzzCycleCrossBlockEdges
        (XZZCapEdges (XZZFig3MainEdges s))
        (XZZCapEdges (XZZFig3MainEdges t)) e) :
    (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).edges[
      (xzzFig3ReplacementEdgeIndex
        (finCongr (Fintype.card_fin m).symm) s t occ).val]? =
    (xzzFig3ReplacementOrderedGraphCode
      (finCongr (Fintype.card_fin m).symm) R s t).edges[
        (xzzFig3ReplacementEdgeIndex
          (finCongr (Fintype.card_fin m).symm) s t occ).val]? := by
  rcases occ with ⟨base, inside⟩
  cases base with
  | inl cross =>
    exact (xzzFig3NumericReplacementCode_crossEdge R s t cross inside).trans
      (replacementOrdered_edge_getElem? R s t ⟨.inl cross, inside⟩).symm
  | inr cycle =>
    exact (xzzFig3NumericReplacementCode_cycleEdge R s t cycle inside).trans
      (replacementOrdered_edge_getElem? R s t ⟨.inr cycle, inside⟩).symm

/-- The complete paid replacement word is literally the ordered finite
code of the typed physical graph. It preserves edge multiplicity and the
cross-before-cycle, occurrence-major, local-edge-major row order. -/
theorem xzzFig3NumericReplacementCode_typed
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (s t : ℕ) :
    xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t =
      xzzFig3ReplacementOrderedGraphCode
        (finCongr (Fintype.card_fin m).symm) R s t := by
  let edge := finCongr (Fintype.card_fin m).symm
  have hvertices :
      (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).vertices =
      (xzzFig3ReplacementOrderedGraphCode edge R s t).vertices := by
    rw [xzzFig3NumericReplacementCode_vertexCount,
      xzzFig3ReplacementOrderedGraphCode_vertexCount,
      xzzTypedRotationTable_length]
    simp only [Fintype.card_fin]
    ring
  have hlength :
      (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).edges.length =
      (xzzFig3ReplacementOrderedGraphCode edge R s t).edges.length := by
    rw [xzzFig3NumericReplacementCode_edgeCount,
      xzzFig3ReplacementOrderedGraphCode_edgeCount,
      xzzTypedRotationTable_length]
    simp only [Fintype.card_fin]
    ring
  have hEdges :
      (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).edges =
      (xzzFig3ReplacementOrderedGraphCode edge R s t).edges := by
    apply List.ext_getElem hlength
    intro i hiNumeric hiTyped
    have hi : i < m * (150 + 72 * s + 36 * t) := by
      have hcount :
          (xzzFig3NumericReplacementCode
            (xzzTypedRotationTable R) s t).edges.length =
              m * (150 + 72 * s + 36 * t) := by
        rw [xzzFig3NumericReplacementCode_edgeCount,
          xzzTypedRotationTable_length]
        ring
      simpa only [hcount] using hiNumeric
    let occ := (xzzFig3ReplacementEdgeIndex edge s t).symm
      ⟨i, by simpa only [Fintype.card_fin] using hi⟩
    have hocc : (xzzFig3ReplacementEdgeIndex edge s t occ).val = i := by
      simp [occ]
    have hread := replacementNumeric_eq_ordered_at_occ R s t occ
    rw [hocc] at hread
    rw [List.getElem?_eq_getElem hiNumeric,
      List.getElem?_eq_getElem hiTyped] at hread
    exact Option.some.inj hread
  cases hNumeric : xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t with
  | mk verticesNumeric edgesNumeric =>
    cases hTyped : xzzFig3ReplacementOrderedGraphCode edge R s t with
    | mk verticesTyped edgesTyped =>
      simp only [hNumeric, hTyped] at hvertices hEdges ⊢
      cases hvertices
      cases hEdges
      rfl

end SymPlGH.Bridge
