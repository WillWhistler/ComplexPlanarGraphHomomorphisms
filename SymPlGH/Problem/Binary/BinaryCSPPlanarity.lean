module

public import SymPlGH.Problem.Binary.BinaryCSPRaw
public import SymPlGH.Statement.PlaneGraphSubdivision
public import SymPlGH.Statement.PlaneGraphUnsubdivide
public import SymPlGH.Statement.PlaneGraphEdgewiseReverse
public import SymPlGH.Statement.PlaneGraphRelabel

/-!
# Planarity of the GH-to-binary-CSP incidence graph

The incidence graph for one binary constraint per GH edge is the
edge-subdivided GH multigraph, with its second half-edge reversed.
The comparison keeps separate midpoint vertices for parallel edges and
for each loop occurrence.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement

private theorem graphToBinaryCSPRaw_args_length_two
    (g : GraphCode) (h : g.Valid)
    (constraint : Fin (graphToBinaryCSPRaw g h).constraints.length) :
    ((graphToBinaryCSPRaw g h).constraints.get constraint).args.length = 2 := by
  obtain ⟨edge, rfl⟩ := (edgeIndexEquiv g h).surjective constraint
  rw [graphToBinaryCSPRaw_get]
  rfl

private def graphToBinaryCSPSlotEquiv
    (g : GraphCode) (h : g.Valid)
    (constraint : Fin (graphToBinaryCSPRaw g h).constraints.length) :
    Fin ((graphToBinaryCSPRaw g h).constraints.get constraint).args.length ≃
      Bool :=
  (finCongr (graphToBinaryCSPRaw_args_length_two g h constraint)).trans
    finTwoEquiv

private def incidenceEdgeToHalf (g : GraphCode) (h : g.Valid) :
    IncidenceEdge (graphToBinaryCSPRaw g h) ≃
      Fin g.edges.length × Bool :=
  ((Equiv.sigmaCongrRight (graphToBinaryCSPSlotEquiv g h)).trans
    (Equiv.sigmaEquivProd _ Bool)).trans
      (Equiv.prodCongr (edgeIndexEquiv g h).symm (Equiv.refl Bool))

private theorem incidenceEdgeToHalf_symm_apply
    (g : GraphCode) (h : g.Valid)
    (edge : Fin g.edges.length) (side : Bool) :
    (incidenceEdgeToHalf g h).symm (edge, side) =
      ⟨edgeIndexEquiv g h edge,
        (graphToBinaryCSPSlotEquiv g h
          (edgeIndexEquiv g h edge)).symm side⟩ := rfl

private theorem incidenceEdgeToHalf_roundtrip
    (g : GraphCode) (h : g.Valid)
    (edge : Fin g.edges.length) (side : Bool) :
    incidenceEdgeToHalf g h
      ⟨edgeIndexEquiv g h edge,
        (graphToBinaryCSPSlotEquiv g h
          (edgeIndexEquiv g h edge)).symm side⟩ =
      (edge, side) := by
  rw [← incidenceEdgeToHalf_symm_apply]
  exact Equiv.apply_symm_apply (incidenceEdgeToHalf g h) (edge, side)

private theorem graphToBinaryCSPSlotEquiv_symm_false
    (g : GraphCode) (h : g.Valid)
    (constraint : Fin (graphToBinaryCSPRaw g h).constraints.length) :
    (graphToBinaryCSPSlotEquiv g h constraint).symm false =
      ⟨0, by rw [graphToBinaryCSPRaw_args_length_two]; decide⟩ := by
  apply Fin.ext
  rfl

private theorem graphToBinaryCSPSlotEquiv_symm_true
    (g : GraphCode) (h : g.Valid)
    (constraint : Fin (graphToBinaryCSPRaw g h).constraints.length) :
    (graphToBinaryCSPSlotEquiv g h constraint).symm true =
      ⟨1, by rw [graphToBinaryCSPRaw_args_length_two]; decide⟩ := by
  apply Fin.ext
  rfl

private theorem incidence_slot_false_endpoint
    (g : GraphCode) (h : g.Valid) (edge : Fin g.edges.length) :
    ((graphToBinaryCSPRaw g h).constraints.get
      (edgeIndexEquiv g h edge)).args.get
      ((graphToBinaryCSPSlotEquiv g h
        (edgeIndexEquiv g h edge)).symm false) =
      (g.toGraph h).src edge := by
  have hslot :
      ((graphToBinaryCSPSlotEquiv g h
        (edgeIndexEquiv g h edge)).symm false).val = 0 := by
    simpa using congrArg Fin.val
      (graphToBinaryCSPSlotEquiv_symm_false g h
        (edgeIndexEquiv g h edge))
  have hindex : (edgeIndexEquiv g h edge).val = edge.val := rfl
  apply Fin.ext
  simp only [List.get_eq_getElem, hslot, hindex]
  simp [graphToBinaryCSPRaw, graphEdgeOccurrence,
    GraphCode.toGraph]

private theorem incidence_slot_true_endpoint
    (g : GraphCode) (h : g.Valid) (edge : Fin g.edges.length) :
    ((graphToBinaryCSPRaw g h).constraints.get
      (edgeIndexEquiv g h edge)).args.get
      ((graphToBinaryCSPSlotEquiv g h
        (edgeIndexEquiv g h edge)).symm true) =
      (g.toGraph h).dst edge := by
  have hslot :
      ((graphToBinaryCSPSlotEquiv g h
        (edgeIndexEquiv g h edge)).symm true).val = 1 := by
    simpa using congrArg Fin.val
      (graphToBinaryCSPSlotEquiv_symm_true g h
        (edgeIndexEquiv g h edge))
  have hindex : (edgeIndexEquiv g h edge).val = edge.val := rfl
  apply Fin.ext
  simp only [List.get_eq_getElem, hslot, hindex]
  simp [graphToBinaryCSPRaw, graphEdgeOccurrence,
    GraphCode.toGraph]

private def incidenceVertexEquiv (g : GraphCode) (h : g.Valid) :
    (Fin g.vertices ⊕ Fin g.edges.length) ≃
      (Fin (graphToBinaryCSPRaw g h).variableCount ⊕
        Fin (graphToBinaryCSPRaw g h).constraints.length) :=
  Equiv.sumCongr (Equiv.refl _) (edgeIndexEquiv g h)

private def incidenceHalfGraph (g : GraphCode) (h : g.Valid) :
    MultiGraph (Fin g.vertices ⊕ Fin g.edges.length)
      (Fin g.edges.length × Bool) :=
  ((g.toGraph h).subdivide).reorient (fun pair => pair.2)

private theorem incidenceGraph_eq_relabel (g : GraphCode) (h : g.Valid) :
    (graphToBinaryCSPRaw g h).incidenceGraph =
      (incidenceHalfGraph g h).relabel
        (incidenceVertexEquiv g h) (incidenceEdgeToHalf g h).symm := by
  unfold BinaryPlanarCSP.Statement.RawCode.incidenceGraph
    MultiGraph.relabel incidenceHalfGraph
    MultiGraph.reorient MultiGraph.subdivide GraphCode.toGraph
  congr 1 <;> funext incidenceEdge
  · obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (incidenceEdgeToHalf g h).symm.surjective incidenceEdge
    cases side
    · simp only [Equiv.symm_symm,
        incidenceEdgeToHalf_symm_apply,
        incidenceEdgeToHalf_roundtrip]
      change Sum.inl _ = Sum.inl _
      exact congrArg Sum.inl (incidence_slot_false_endpoint g h edge)
    · simp only [Equiv.symm_symm,
        incidenceEdgeToHalf_symm_apply,
        incidenceEdgeToHalf_roundtrip]
      change Sum.inl _ = Sum.inl _
      exact congrArg Sum.inl (incidence_slot_true_endpoint g h edge)
  · obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (incidenceEdgeToHalf g h).symm.surjective incidenceEdge
    cases side <;>
      simp only [Equiv.symm_symm,
        incidenceEdgeToHalf_symm_apply,
        incidenceEdgeToHalf_roundtrip] <;>
      rfl

/-- Subdividing each GH edge into its two CSP incidence slots preserves
the public plane promise, including loops and parallel occurrences. -/
theorem graphToBinaryCSPRaw_isPlane (g : GraphCode) (h : g.Valid)
    (hplane : (g.toGraph h).IsPlane) :
    (graphToBinaryCSPRaw g h).IsPlane := by
  rw [BinaryPlanarCSP.Statement.RawCode.IsPlane]
  rw [incidenceGraph_eq_relabel]
  exact ((hplane.subdivide).reorient (fun pair => pair.2)).relabel
    (incidenceVertexEquiv g h) (incidenceEdgeToHalf g h).symm

/-- The official binary-CSP input with one binary occurrence for each
GH edge. The geometric promise is proved from the GH input promise. -/
noncomputable def PlaneGraphInput.toBinaryCSPInput {q : ℕ}
    (P : Presentation q) (input : PlaneGraphInput) :
    BinaryPlanarCSP.Statement.PlaneInput (binaryPresentation P) := by
  let h : input.val.Valid := Classical.choose input.property
  exact ⟨graphToBinaryCSPRaw input.val h,
    graphToBinaryCSPRaw_wellFormed P input.val h,
    graphToBinaryCSPRaw_isPlane input.val h
      (Classical.choose_spec input.property)⟩

end SymPlGH.GHStatement
