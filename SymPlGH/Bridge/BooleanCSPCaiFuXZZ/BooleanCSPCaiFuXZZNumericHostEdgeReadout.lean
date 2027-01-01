module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZGlobalEndpointReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonNumericExact

/-! Source rotation edge readout for the numeric replacement fold. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.MultiGraph
open PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization
open PlanarHom.RadialPotts.Assembly
open Classical

/-- The first physical host rows are exactly the typed parallel cross
edges, with the two terminal endpoints in their ordered orientation. -/
theorem xzzTypedRotation_crossHostEdge
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (source : Fin m) (copy : Fin 2) :
    ((xzzDoublePolygonNumericCode (xzzTypedRotationTable R)).edges.take
      (xzzTypedRotationTable R).length)[2 * source.val + copy.val]? =
      some
        (((xzzFig3CycleOccurrenceIndex
            (finCongr (Fintype.card_fin m).symm)
            ((caiFuXZZDoublePolygon R).src (.inl (source, copy)))).val),
          ((xzzFig3CycleOccurrenceIndex
            (finCongr (Fintype.card_fin m).symm)
            ((caiFuXZZDoublePolygon R).dst (.inl (source, copy)))).val)) := by
  let rotation := xzzTypedRotationTable R
  have hlength : rotation.length = 2 * m := xzzTypedRotationTable_length R
  have hindex : 2 * source.val + copy.val < rotation.length := by
    rw [hlength]
    have := source.isLt
    have := copy.isLt
    omega
  rw [List.getElem?_take, ite_eq_left hindex]
  have htotal : 2 * source.val + copy.val <
      (xzzDoublePolygonNumericCode rotation).edges.length := by
    rw [xzzDoublePolygonNumericCode_edges_length, hlength]
    omega
  rw [List.getElem?_eq_getElem htotal]
  have hrow :
      (xzzDoublePolygonNumericCode rotation).edges[
        2 * source.val + copy.val]'htotal =
      (2 * (2 * source.val + copy.val) + 1,
        2 * (2 * source.val + copy.val)) := by
    simpa only [finCongr_apply, Fin.val_cast] using
      (xzzDoublePolygonNumericCode_externalRow
        (finCongr (Fintype.card_fin m).symm) rotation
        (by simpa using hlength) source copy)
  rw [hrow]
  exact congrArg some (by
    simpa only [finCongr_apply, Fin.val_cast] using
      ((xzzDoublePolygonOrderedCode_externalRow
        (finCongr (Fintype.card_fin m).symm) R source copy).symm.trans
        (xzzDoublePolygonOrderedCode_edgeAt
          (finCongr (Fintype.card_fin m).symm) R
          (.inl (source, copy)))))

/-- The dropped host suffix is exactly the source-rotation polygon side
list, in typed doubled-dart order. -/
theorem xzzTypedRotation_cycleHostEdge
    {V : Type} {m : ℕ} {G : MultiGraph V (Fin m)}
    (R : RotationRows G) (cycle : Dart (Fin m × Fin 2)) :
    ((xzzDoublePolygonNumericCode (xzzTypedRotationTable R)).edges.drop
      (xzzTypedRotationTable R).length)[
        (xzzFig3CycleOccurrenceIndex
          (finCongr (Fintype.card_fin m).symm) cycle).val]? =
      some
        (((xzzFig3CycleOccurrenceIndex
            (finCongr (Fintype.card_fin m).symm)
            ((caiFuXZZDoublePolygon R).src (.inr cycle))).val),
          ((xzzFig3CycleOccurrenceIndex
            (finCongr (Fintype.card_fin m).symm)
            ((caiFuXZZDoublePolygon R).dst (.inr cycle))).val)) := by
  let rotation := xzzTypedRotationTable R
  let edge := finCongr (Fintype.card_fin m).symm
  rw [List.getElem?_drop]
  have hlength : rotation.length = 2 * m := xzzTypedRotationTable_length R
  have htotal : rotation.length +
      (xzzFig3CycleOccurrenceIndex edge cycle).val <
      (xzzDoublePolygonNumericCode rotation).edges.length := by
    rw [xzzDoublePolygonNumericCode_edges_length, hlength]
    have hcycle : (xzzFig3CycleOccurrenceIndex edge cycle).val < 4 * m := by
      simpa only [Fintype.card_fin] using
        (xzzFig3CycleOccurrenceIndex edge cycle).isLt
    omega
  have hcode := xzzDoublePolygonNumericCode_typed R
  rw [congrArg (fun graph : PlanarHom.Complexity.GraphCode => graph.edges) hcode]
  have htotalTyped : rotation.length +
      (xzzFig3CycleOccurrenceIndex edge cycle).val <
      (xzzDoublePolygonOrderedCode edge R).edges.length := by
    rw [← hcode]
    exact htotal
  rw [List.getElem?_eq_getElem htotalTyped]
  have hindex :
      (xzzFiniteGraphCodeEdgeEquiv
        (caiFuXZZDoublePolygon R)
        (xzzDoublePolygonVertexCardIndex edge)
        (xzzDoublePolygonEdgeIndex edge) (.inr cycle)).val =
      rotation.length + (xzzFig3CycleOccurrenceIndex edge cycle).val := by
    rcases cycle with ⟨⟨source, copy⟩, side⟩
    simp only [xzzFiniteGraphCodeEdgeEquiv, Equiv.trans_apply,
      finCongr_apply, Fin.val_cast]
    rw [xzzDoublePolygonEdgeIndex_polygon_val]
    rw [xzzFig3CycleOccurrenceIndex_val]
    rw [hlength]
    simp only [Fintype.card_fin]
    omega
  have hfin :
      xzzFiniteGraphCodeEdgeEquiv
        (caiFuXZZDoublePolygon R)
        (xzzDoublePolygonVertexCardIndex edge)
        (xzzDoublePolygonEdgeIndex edge) (.inr cycle) =
      ⟨rotation.length + (xzzFig3CycleOccurrenceIndex edge cycle).val,
        htotalTyped⟩ := Fin.ext hindex
  have hreadout := xzzDoublePolygonOrderedCode_edgeAt edge R (.inr cycle)
  rw [hfin] at hreadout
  have hget :
      (xzzDoublePolygonOrderedCode edge R).edges.get
        ⟨rotation.length + (xzzFig3CycleOccurrenceIndex edge cycle).val,
          htotalTyped⟩ =
      (xzzDoublePolygonOrderedCode edge R).edges[
        rotation.length + (xzzFig3CycleOccurrenceIndex edge cycle).val] := rfl
  exact congrArg some (hget.symm.trans hreadout)

end SymPlGH.Bridge
