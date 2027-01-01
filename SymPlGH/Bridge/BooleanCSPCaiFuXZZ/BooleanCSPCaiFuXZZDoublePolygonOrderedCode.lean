module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZFig3ReplacementIndex
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZPublicComputedHostEuler

/-! Ordered endpoint-list code for the doubled polygon before device insertion. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.Complexity
open PlanarHom.ParallelSource
open Classical

noncomputable section

variable {V E : Type} [Fintype E] [DecidableEq (Dart E)]
  {G : MultiGraph V E}

/-- External edges precede polygon sides, both in the literal copy-dart
order. This is the order of the source-paid printer. -/
def xzzDoublePolygonEdgeIndex (edge : E ≃ Fin (Fintype.card E)) :
    ((E × Fin 2) ⊕ Dart (E × Fin 2)) ≃
      Fin (Fintype.card ((E × Fin 2) ⊕ Dart (E × Fin 2))) :=
  ((Equiv.sumCongr (xzzFig3CrossOccurrenceIndex edge)
      (xzzFig3CycleOccurrenceIndex edge)).trans finSumFinEquiv).trans
    (finCongr (by simp [Dart, Fintype.card_sum, Fintype.card_prod]; omega)).symm

omit [DecidableEq (Dart E)] in
/-- The external edge of copy `copy` of an edge `e` of the double polygon has index `2 * e + copy`. -/
theorem xzzDoublePolygonEdgeIndex_external_val
    (edge : E ≃ Fin (Fintype.card E)) (source : E) (copy : Fin 2) :
    (xzzDoublePolygonEdgeIndex edge (.inl (source, copy))).val =
      2 * (edge source).val + copy.val := by
  simp [xzzDoublePolygonEdgeIndex, xzzFig3CrossOccurrenceIndex_val,
    finSumFinEquiv_apply_left, finCongr]

omit [DecidableEq (Dart E)] in
/-- The polygon edge on side `side` of copy `copy` of an edge `e` of the double polygon has index
    `2 * |E| + 2 * (2 * e + copy) + side`. -/
theorem xzzDoublePolygonEdgeIndex_polygon_val
    (edge : E ≃ Fin (Fintype.card E))
    (source : E) (copy : Fin 2) (side : Bool) :
    (xzzDoublePolygonEdgeIndex edge (.inr ((source, copy), side))).val =
      2 * Fintype.card E +
        2 * (2 * (edge source).val + copy.val) +
          (finTwoEquiv.symm side).val := by
  simp [xzzDoublePolygonEdgeIndex, xzzFig3CycleOccurrenceIndex_val,
    finSumFinEquiv_apply_right, finCongr]
  omega

/-- The exact finite graph code for the doubled polygon, before any
Fig. 3 block has been inserted. -/
def xzzDoublePolygonVertexCardIndex (edge : E ≃ Fin (Fintype.card E)) :
    Dart (E × Fin 2) ≃ Fin (Fintype.card (Dart (E × Fin 2))) :=
  (xzzFig3CycleOccurrenceIndex edge).trans
    (finCongr (by simp [Dart, Fintype.card_prod]; omega)).symm

/-- The ordered endpoint-list code of the doubled polygon. -/
def xzzDoublePolygonOrderedCode (edge : E ≃ Fin (Fintype.card E))
    (R : RotationRows G) : GraphCode :=
  xzzFiniteGraphCode (caiFuXZZDoublePolygon R)
    (xzzDoublePolygonVertexCardIndex edge)
    (xzzDoublePolygonEdgeIndex edge)

private theorem finiteGraphCode_edgeReadout
    {W T : Type} [Fintype W] [Fintype T]
    (H : MultiGraph W T)
    (vertex : W ≃ Fin (Fintype.card W))
    (indexedEdge : T ≃ Fin (Fintype.card T)) (occurrence : T) :
    (xzzFiniteGraphCode H vertex indexedEdge).edges.get
      (xzzFiniteGraphCodeEdgeEquiv H vertex indexedEdge occurrence) =
      ((vertex (H.src occurrence)).val,
        (vertex (H.dst occurrence)).val) := by
  let i := xzzFiniteGraphCodeIncidenceEquiv H vertex indexedEdge
  have hs := i.src_eq occurrence
  have hd := i.dst_eq occurrence
  apply Prod.ext
  · exact congrArg Fin.val hs
  · exact congrArg Fin.val hd

/-- At any chosen edge occurrence, the ordered list records the literal
source and target of that very multigraph edge. This includes parallel
copies and polygon sides. -/
theorem xzzDoublePolygonOrderedCode_edgeAt
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (occurrence : (E × Fin 2) ⊕ Dart (E × Fin 2)) :
    (xzzDoublePolygonOrderedCode edge R).edges.get
      (xzzFiniteGraphCodeEdgeEquiv
        (caiFuXZZDoublePolygon R)
        (xzzDoublePolygonVertexCardIndex edge)
        (xzzDoublePolygonEdgeIndex edge) occurrence) =
      ((xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).src occurrence)).val,
       (xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).dst occurrence)).val) := by
  simpa [xzzDoublePolygonOrderedCode,
    xzzDoublePolygonVertexCardIndex, finCongr] using
    finiteGraphCode_edgeReadout (caiFuXZZDoublePolygon R)
      (xzzDoublePolygonVertexCardIndex edge)
      (xzzDoublePolygonEdgeIndex edge) occurrence

/-- The first `2m` output rows are literal parallel copies of each
source edge. Their endpoint numbers are independent of the rotation. -/
theorem xzzDoublePolygonOrderedCode_externalRow
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (source : E) (copy : Fin 2) :
    (xzzDoublePolygonOrderedCode edge R).edges.get
      (xzzFiniteGraphCodeEdgeEquiv
        (caiFuXZZDoublePolygon R)
        (xzzDoublePolygonVertexCardIndex edge)
        (xzzDoublePolygonEdgeIndex edge) (.inl (source, copy))) =
      (2 * (2 * (edge source).val + copy.val) + 1,
        2 * (2 * (edge source).val + copy.val)) := by
  rw [xzzDoublePolygonOrderedCode_edgeAt]
  change ((xzzFig3CycleOccurrenceIndex edge ((source, copy), true)).val,
      (xzzFig3CycleOccurrenceIndex edge ((source, copy), false)).val) = _
  simp [xzzFig3CycleOccurrenceIndex_val, finTwoEquiv]

/-- The next `4m` rows are the literal polygon sides. Their first
endpoint is the numbered source dart; the second is its computed
doubled-rotation successor. -/
theorem xzzDoublePolygonOrderedCode_polygonRow
    (edge : E ≃ Fin (Fintype.card E)) (R : RotationRows G)
    (dart : Dart (E × Fin 2)) :
    (xzzDoublePolygonOrderedCode edge R).edges.get
      (xzzFiniteGraphCodeEdgeEquiv
        (caiFuXZZDoublePolygon R)
        (xzzDoublePolygonVertexCardIndex edge)
        (xzzDoublePolygonEdgeIndex edge) (.inr dart)) =
      ((xzzFig3CycleOccurrenceIndex edge dart).val,
        (xzzFig3CycleOccurrenceIndex edge ((rows R 2).rotation dart)).val) := by
  rw [xzzDoublePolygonOrderedCode_edgeAt]
  rfl

/-- Numeric vertex address of the first doubled copy of a numbered
source dart. The reversed copy order at a false-end dart is visible
in this formula. -/
def xzzCopyZeroAddress (sourceDart : ℕ) : ℕ :=
  if sourceDart % 2 = 0 then 2 * sourceDart + 2 else 2 * sourceDart - 1

/-- Numeric vertex address of the second doubled copy. -/
def xzzCopyOneAddress (sourceDart : ℕ) : ℕ :=
  if sourceDart % 2 = 0 then 2 * sourceDart else 2 * sourceDart + 1

omit [DecidableEq (Dart E)] in
/-- The address of copy zero is its cycle index. -/
theorem xzzCopyZeroAddress_eq_cycleIndex
    (edge : E ≃ Fin (Fintype.card E)) (base : Dart E) :
    xzzCopyZeroAddress (2 * (edge base.1).val + if base.2 then 1 else 0) =
      (xzzFig3CycleOccurrenceIndex edge
        (copyDart base (0 : Fin 2))).val := by
  rcases base with ⟨source, side⟩
  cases side <;>
    simp [xzzCopyZeroAddress, xzzFig3CycleOccurrenceIndex_val,
      copyDart, orientedIndex, finTwoEquiv, Nat.add_mod] <;>
    omega

omit [DecidableEq (Dart E)] in
/-- The address of copy one is its cycle index. -/
theorem xzzCopyOneAddress_eq_cycleIndex
    (edge : E ≃ Fin (Fintype.card E)) (base : Dart E) :
    xzzCopyOneAddress (2 * (edge base.1).val + if base.2 then 1 else 0) =
      (xzzFig3CycleOccurrenceIndex edge
        (copyDart base (1 : Fin 2))).val := by
  rcases base with ⟨source, side⟩
  cases side <;>
    simp [xzzCopyOneAddress, xzzFig3CycleOccurrenceIndex_val,
      copyDart, orientedIndex, finTwoEquiv, Nat.add_mod]

end
end SymPlGH.Bridge
