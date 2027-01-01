module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZNumericHostEdgeReadout

/-! Pointwise correspondence between printed replacement edges and the
ordered tagged edges of the physical replacement graph. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization

/-- Each cross edge of the numeric replacement code is stored at its replacement edge index as the
    pair of replacement vertex indices of its endpoints. -/
theorem xzzFig3NumericReplacementCode_crossEdge
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (s t : ℕ)
    (cross : Fin m × Fin 2)
    (inside : XZZCapEdges (XZZFig3MainEdges t)) :
    (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).edges[
      (xzzFig3ReplacementEdgeIndex
        (finCongr (Fintype.card_fin m).symm) s t
        ⟨.inl cross, inside⟩).val]? =
      some
        ((xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
              (xzzCycleCrossInternal
                (E := Fin m) (XZZCapInternal (XZZFig3MainInternal s))
                  (XZZCapInternal (XZZFig3MainInternal t)))
              (.inl cross) ((xzzFig3SBlock t).src inside))).val,
          (xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
              (xzzCycleCrossInternal
                (E := Fin m) (XZZCapInternal (XZZFig3MainInternal s))
                  (XZZCapInternal (XZZFig3MainInternal t)))
              (.inl cross) ((xzzFig3SBlock t).dst inside))).val) := by
  let rotation := xzzTypedRotationTable R
  let edge := finCongr (Fintype.card_fin m).symm
  let host := xzzDoublePolygonNumericCode rotation
  let crossCode := xzzCapNumericGraphCode (xzzFig3MainNumericCode t)
  let cycleCode := xzzCapNumericGraphCode (xzzFig3MainNumericCode s)
  have hlength : rotation.length = 2 * m := xzzTypedRotationTable_length R
  have htake : (host.edges.take rotation.length).length = rotation.length := by
    rw [List.length_take, xzzDoublePolygonNumericCode_edges_length]
    omega
  have hcrossLength : crossCode.edges.length = 25 + 18 * t := by
    simp [crossCode, xzzFig3MainNumericCode, xzzCapNumericGraphCode_edgeCount]
    omega
  have hrowLt : (xzzFig3CrossOccurrenceIndex edge cross).val <
      (host.edges.take rotation.length).length := by
    rw [htake, hlength]
    simpa only [Fintype.card_fin] using
      (xzzFig3CrossOccurrenceIndex edge cross).isLt
  let row : Fin (host.edges.take rotation.length).length :=
    ⟨(xzzFig3CrossOccurrenceIndex edge cross).val, hrowLt⟩
  let column : Fin crossCode.edges.length :=
    ⟨(xzzFig3SBlockEdgeIndex t inside).val, by
      rw [hcrossLength]
      have := (xzzFig3SBlockEdgeIndex t inside).isLt
      omega⟩
  have hrowSome : (host.edges.take rotation.length)[row.val]? =
      some
        (((xzzFig3CycleOccurrenceIndex edge
            ((caiFuXZZDoublePolygon R).src (.inl cross))).val),
          (xzzFig3CycleOccurrenceIndex edge
            ((caiFuXZZDoublePolygon R).dst (.inl cross))).val) := by
    rcases cross with ⟨source, copy⟩
    simpa only [row, edge, rotation, host,
      xzzFig3CrossOccurrenceIndex_val,
      finCongr_apply, Fin.val_cast] using
      (xzzTypedRotation_crossHostEdge R source copy)
  have hlocalSome : crossCode.edges[column.val]? =
      some ((xzzFig3SBlockVertexIndex t ((xzzFig3SBlock t).src inside)).val,
        (xzzFig3SBlockVertexIndex t ((xzzFig3SBlock t).dst inside)).val) :=
    xzzFig3CapNumericCode_edgeReadout t inside
  have hrow : (host.edges.take rotation.length).get row =
      ((xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).src (.inl cross))).val,
        (xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).dst (.inl cross))).val) := by
    rw [List.get_eq_getElem]
    exact Option.some.inj (by
      simpa only [List.getElem?_eq_getElem row.isLt] using hrowSome)
  have hlocal : crossCode.edges.get column =
      ((xzzFig3SBlockVertexIndex t ((xzzFig3SBlock t).src inside)).val,
        (xzzFig3SBlockVertexIndex t ((xzzFig3SBlock t).dst inside)).val) := by
    rw [List.get_eq_getElem]
    exact Option.some.inj (by
      simpa only [List.getElem?_eq_getElem column.isLt] using hlocalSome)
  have hvertices : host.vertices = 4 * m := by
    simp only [host, xzzDoublePolygonNumericCode_vertices]
    omega
  have hprivate : crossCode.vertices - 2 = 16 + 12 * t := by
    simp [crossCode, xzzFig3MainNumericCode]
    omega
  have hindex := xzzFig3ReplacementEdgeIndex_cross edge s t cross inside
  have hindexRaw :
      (xzzFig3ReplacementEdgeIndex edge s t ⟨.inl cross, inside⟩).val =
      row.val * crossCode.edges.length + column.val := by
    calc
      _ = (xzzFig3CrossOccurrenceIndex edge cross).val * (25 + 18 * t) +
          (xzzFig3SBlockEdgeIndex t inside).val := hindex
      _ = row.val * crossCode.edges.length + column.val := by
        simp only [row, column, hcrossLength]
  have hnum := xzzTwoBlockNumericCode_cross_getElem?
    host crossCode cycleCode rotation.length row column
  rw [hindexRaw]
  change (xzzTwoBlockNumericCode host crossCode cycleCode rotation.length).edges[
    row.val * crossCode.edges.length + column.val]? = _
  rw [hnum, hrow, hlocal, hvertices, hprivate]
  exact congrArg some (Prod.ext
    (by simpa only [xzzNumericBlockEdge, row, Fintype.card_fin] using
      (xzzFig3CrossNumericEndpoint_eq_typed edge R s t cross
        ((xzzFig3SBlock t).src inside)))
    (by simpa only [xzzNumericBlockEdge, row, Fintype.card_fin] using
      (xzzFig3CrossNumericEndpoint_eq_typed edge R s t cross
        ((xzzFig3SBlock t).dst inside))))

/-- A printed cycle-block edge has the exact endpoint pair of its tagged
physical occurrence, after all cross-block edge rows. -/
theorem xzzFig3NumericReplacementCode_cycleEdge
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (s t : ℕ)
    (cycle : Dart (Fin m × Fin 2))
    (inside : XZZCapEdges (XZZFig3MainEdges s)) :
    (xzzFig3NumericReplacementCode (xzzTypedRotationTable R) s t).edges[
      (xzzFig3ReplacementEdgeIndex
        (finCongr (Fintype.card_fin m).symm) s t
        ⟨.inr cycle, inside⟩).val]? =
      some
        ((xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
              (xzzCycleCrossInternal
                (E := Fin m) (XZZCapInternal (XZZFig3MainInternal s))
                  (XZZCapInternal (XZZFig3MainInternal t)))
              (.inr cycle) ((xzzFig3SBlock s).src inside))).val,
          (xzzFig3ReplacementVertexIndex
            (finCongr (Fintype.card_fin m).symm) s t
            (xzzBlockEndpoint (caiFuXZZDoublePolygon R)
              (xzzCycleCrossInternal
                (E := Fin m) (XZZCapInternal (XZZFig3MainInternal s))
                  (XZZCapInternal (XZZFig3MainInternal t)))
              (.inr cycle) ((xzzFig3SBlock s).dst inside))).val) := by
  let rotation := xzzTypedRotationTable R
  let edge := finCongr (Fintype.card_fin m).symm
  let host := xzzDoublePolygonNumericCode rotation
  let crossCode := xzzCapNumericGraphCode (xzzFig3MainNumericCode t)
  let cycleCode := xzzCapNumericGraphCode (xzzFig3MainNumericCode s)
  have hlength : rotation.length = 2 * m := xzzTypedRotationTable_length R
  have htake : (host.edges.take rotation.length).length = rotation.length := by
    rw [List.length_take, xzzDoublePolygonNumericCode_edges_length]
    omega
  have hdrop : (host.edges.drop rotation.length).length = 4 * m := by
    rw [List.length_drop, xzzDoublePolygonNumericCode_edges_length, hlength]
    omega
  have hcrossLength : crossCode.edges.length = 25 + 18 * t := by
    simp [crossCode, xzzFig3MainNumericCode, xzzCapNumericGraphCode_edgeCount]
    omega
  have hcycleLength : cycleCode.edges.length = 25 + 18 * s := by
    simp [cycleCode, xzzFig3MainNumericCode, xzzCapNumericGraphCode_edgeCount]
    omega
  have hrowLt : (xzzFig3CycleOccurrenceIndex edge cycle).val <
      (host.edges.drop rotation.length).length := by
    rw [hdrop]
    simpa only [Fintype.card_fin] using
      (xzzFig3CycleOccurrenceIndex edge cycle).isLt
  let row : Fin (host.edges.drop rotation.length).length :=
    ⟨(xzzFig3CycleOccurrenceIndex edge cycle).val, hrowLt⟩
  let column : Fin cycleCode.edges.length :=
    ⟨(xzzFig3SBlockEdgeIndex s inside).val, by
      rw [hcycleLength]
      have := (xzzFig3SBlockEdgeIndex s inside).isLt
      omega⟩
  have hrowSome : (host.edges.drop rotation.length)[row.val]? =
      some
        (((xzzFig3CycleOccurrenceIndex edge
            ((caiFuXZZDoublePolygon R).src (.inr cycle))).val),
          (xzzFig3CycleOccurrenceIndex edge
            ((caiFuXZZDoublePolygon R).dst (.inr cycle))).val) := by
    simpa only [row, edge, rotation, host] using
      (xzzTypedRotation_cycleHostEdge R cycle)
  have hlocalSome : cycleCode.edges[column.val]? =
      some ((xzzFig3SBlockVertexIndex s ((xzzFig3SBlock s).src inside)).val,
        (xzzFig3SBlockVertexIndex s ((xzzFig3SBlock s).dst inside)).val) :=
    xzzFig3CapNumericCode_edgeReadout s inside
  have hrow : (host.edges.drop rotation.length).get row =
      ((xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).src (.inr cycle))).val,
        (xzzFig3CycleOccurrenceIndex edge
          ((caiFuXZZDoublePolygon R).dst (.inr cycle))).val) := by
    rw [List.get_eq_getElem]
    exact Option.some.inj (by
      simpa only [List.getElem?_eq_getElem row.isLt] using hrowSome)
  have hlocal : cycleCode.edges.get column =
      ((xzzFig3SBlockVertexIndex s ((xzzFig3SBlock s).src inside)).val,
        (xzzFig3SBlockVertexIndex s ((xzzFig3SBlock s).dst inside)).val) := by
    rw [List.get_eq_getElem]
    exact Option.some.inj (by
      simpa only [List.getElem?_eq_getElem column.isLt] using hlocalSome)
  have hvertices : host.vertices = 4 * m := by
    simp only [host, xzzDoublePolygonNumericCode_vertices]
    omega
  have hcrossPrivate : crossCode.vertices - 2 = 16 + 12 * t := by
    simp [crossCode, xzzFig3MainNumericCode]
    omega
  have hcyclePrivate : cycleCode.vertices - 2 = 16 + 12 * s := by
    simp [cycleCode, xzzFig3MainNumericCode]
    omega
  have hindex := xzzFig3ReplacementEdgeIndex_cycle edge s t cycle inside
  have hindexRaw :
      (xzzFig3ReplacementEdgeIndex edge s t ⟨.inr cycle, inside⟩).val =
      (host.edges.take rotation.length).length * crossCode.edges.length +
        row.val * cycleCode.edges.length + column.val := by
    calc
      _ = 2 * Fintype.card (Fin m) * (25 + 18 * t) +
          (xzzFig3CycleOccurrenceIndex edge cycle).val * (25 + 18 * s) +
          (xzzFig3SBlockEdgeIndex s inside).val := hindex
      _ = (host.edges.take rotation.length).length * crossCode.edges.length +
          row.val * cycleCode.edges.length + column.val := by
        simp only [row, column, hcrossLength, hcycleLength,
          Fintype.card_fin]
        rw [htake, hlength]
  have hprivateBase :
      rotation.length * (16 + 12 * t) + row.val * (16 + 12 * s) =
      2 * Fintype.card (Fin m) * (16 + 12 * t) +
        (xzzFig3CycleOccurrenceIndex edge cycle).val * (16 + 12 * s) := by
    simp only [row, Fintype.card_fin, hlength]
  have hnum := xzzTwoBlockNumericCode_cycle_getElem?
    host crossCode cycleCode rotation.length row column
  rw [hindexRaw]
  change (xzzTwoBlockNumericCode host crossCode cycleCode rotation.length).edges[
    (host.edges.take rotation.length).length * crossCode.edges.length +
      row.val * cycleCode.edges.length + column.val]? = _
  rw [hnum, hrow, hlocal, hvertices, hcrossPrivate, hcyclePrivate,
    htake, hprivateBase]
  exact congrArg some (Prod.ext
    (by simpa only [xzzNumericBlockEdge, row, Fintype.card_fin] using
      (xzzFig3CycleNumericEndpoint_eq_typed edge R s t cycle
        ((xzzFig3SBlock s).src inside)))
    (by simpa only [xzzNumericBlockEdge, row, Fintype.card_fin] using
      (xzzFig3CycleNumericEndpoint_eq_typed edge R s t cycle
        ((xzzFig3SBlock s).dst inside))))

end SymPlGH.Bridge
