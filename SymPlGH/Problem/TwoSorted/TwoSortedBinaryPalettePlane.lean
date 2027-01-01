module

public import SymPlGH.Problem.TwoSorted.TwoSortedBinaryPalette

/-!
# Plane promise for the labelled binary-palette query

Changing the binary palette label at an edge changes no incidence slot.
The incidence graph is therefore a relabelling of the ordinary graph-to-CSP
subdivision, including loops and repeated edge occurrences.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement

private theorem list_get_cast_of_eq {α : Type} {xs ys : List α}
    (h : xs = ys) (i : Fin xs.length) :
    ys.get (Fin.cast (congrArg List.length h) i) = xs.get i := by
  subst ys
  rfl

private def baseCSPRaw (g : GraphCode) (h : g.Valid) : RawCode :=
  SymPlGH.GHStatement.graphToBinaryCSPRaw g.toOrdinaryCode
    (g.toOrdinaryCode_valid h)

private def constraintEquiv (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    Fin (labelledBlockCSPRaw g h labels).constraints.length ≃
      Fin (baseCSPRaw g h).constraints.length :=
  finCongr (by
    simp [baseCSPRaw, labelledBlockCSPRaw,
      SymPlGH.GHStatement.graphToBinaryCSPRaw, GraphCode.toOrdinaryCode])

private theorem occurrence_args_eq (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool)
    (i : Fin (labelledBlockCSPRaw g h labels).constraints.length) :
    ((labelledBlockCSPRaw g h labels).constraints.get i).args =
      ((baseCSPRaw g h).constraints.get
        (constraintEquiv g h labels i)).args := by
  obtain ⟨e, rfl⟩ :=
    (finCongr (labelledBlockCSPRaw_constraints_length g h labels).symm).surjective i
  rw [finCongr_apply, labelledBlockCSPRaw_get]
  have hi :
      constraintEquiv g h labels
          (Fin.cast (labelledBlockCSPRaw_constraints_length g h labels).symm e) =
        SymPlGH.GHStatement.edgeIndexEquiv g.toOrdinaryCode
          (g.toOrdinaryCode_valid h) (g.edgeEquiv e) := by
    apply Fin.ext
    rfl
  rw [hi]
  rw [show ((baseCSPRaw g h).constraints.get
      (SymPlGH.GHStatement.edgeIndexEquiv g.toOrdinaryCode
        (g.toOrdinaryCode_valid h) (g.edgeEquiv e))) =
      SymPlGH.GHStatement.graphEdgeOccurrence g.toOrdinaryCode
        (g.toOrdinaryCode_valid h) (g.edgeEquiv e) from
    SymPlGH.GHStatement.graphToBinaryCSPRaw_get g.toOrdinaryCode
      (g.toOrdinaryCode_valid h) (g.edgeEquiv e)]
  simp [blockEdgeOccurrence, SymPlGH.GHStatement.graphEdgeOccurrence,
    GraphCode.toOrdinaryCode]
  rfl

private def incidenceEdgeEquiv (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    IncidenceEdge (labelledBlockCSPRaw g h labels) ≃
      IncidenceEdge (baseCSPRaw g h) :=
  Equiv.sigmaCongr (constraintEquiv g h labels)
    (fun i => finCongr
      (congrArg List.length (occurrence_args_eq g h labels i)))

private def incidenceVertexEquiv (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool) :
    (Fin (labelledBlockCSPRaw g h labels).variableCount ⊕
      Fin (labelledBlockCSPRaw g h labels).constraints.length) ≃
      (Fin (baseCSPRaw g h).variableCount ⊕
        Fin (baseCSPRaw g h).constraints.length) :=
  Equiv.sumCongr (Equiv.refl _) (constraintEquiv g h labels)

private theorem incidence_src_eq (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool)
    (e : IncidenceEdge (labelledBlockCSPRaw g h labels)) :
    (baseCSPRaw g h).incidenceGraph.src
        (incidenceEdgeEquiv g h labels e) =
      incidenceVertexEquiv g h labels
        ((labelledBlockCSPRaw g h labels).incidenceGraph.src e) := by
  rcases e with ⟨i, slot⟩
  apply congrArg Sum.inl
  apply Fin.ext
  change
    (((baseCSPRaw g h).constraints.get
      (constraintEquiv g h labels i)).args.get
        (Fin.cast (congrArg List.length
          (occurrence_args_eq g h labels i)) slot)).val =
    (((labelledBlockCSPRaw g h labels).constraints.get i).args.get slot).val
  exact congrArg Fin.val
    (list_get_cast_of_eq (occurrence_args_eq g h labels i) slot)

private theorem incidence_dst_eq (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool)
    (e : IncidenceEdge (labelledBlockCSPRaw g h labels)) :
    (baseCSPRaw g h).incidenceGraph.dst
        (incidenceEdgeEquiv g h labels e) =
      incidenceVertexEquiv g h labels
        ((labelledBlockCSPRaw g h labels).incidenceGraph.dst e) := by
  rcases e with ⟨i, slot⟩
  rfl

/-- Every planar two-sorted graph remains plane when its ordered edges
choose independently between the two fixed binary signatures. -/
theorem labelledBlockCSPRaw_isPlane (g : GraphCode) (h : g.Valid)
    (labels : Fin g.edges.length → Bool)
    (hplane : (g.toGraph h).IsPlane) :
    (labelledBlockCSPRaw g h labels).IsPlane := by
  have hbase : (baseCSPRaw g h).IsPlane :=
    SymPlGH.GHStatement.graphToBinaryCSPRaw_isPlane
      g.toOrdinaryCode (g.toOrdinaryCode_valid h)
      (by
        obtain ⟨hpublic, hpublicPlane⟩ :=
          PlaneInput.toOrdinaryCode_plane (⟨g, ⟨h, hplane⟩⟩ : PlaneInput)
        simpa only [Subsingleton.elim hpublic (g.toOrdinaryCode_valid h)]
          using hpublicPlane)
  have hgraph : (baseCSPRaw g h).incidenceGraph =
      ((labelledBlockCSPRaw g h labels).incidenceGraph).relabel
        (incidenceVertexEquiv g h labels)
        (incidenceEdgeEquiv g h labels) := by
    let G := (baseCSPRaw g h).incidenceGraph
    let H := ((labelledBlockCSPRaw g h labels).incidenceGraph).relabel
      (incidenceVertexEquiv g h labels)
      (incidenceEdgeEquiv g h labels)
    have hsrc : G.src = H.src := by
      funext e
      have he := incidence_src_eq g h labels
        ((incidenceEdgeEquiv g h labels).symm e)
      simpa [G, H, MultiGraph.relabel] using he
    have hdst : G.dst = H.dst := by
      funext e
      have he := incidence_dst_eq g h labels
        ((incidenceEdgeEquiv g h labels).symm e)
      simpa [G, H, MultiGraph.relabel] using he
    change G = H
    change (MultiGraph.mk G.src G.dst) = (MultiGraph.mk H.src H.dst)
    exact (MultiGraph.mk.injEq G.src G.dst H.src H.dst).mpr
      ⟨hsrc, hdst⟩
  change (baseCSPRaw g h).incidenceGraph.IsPlane at hbase
  rw [hgraph] at hbase
  exact MultiGraph.IsPlane.of_relabel
    (incidenceVertexEquiv g h labels)
    (incidenceEdgeEquiv g h labels) hbase

/-- The canonical checked query for a fixed two-table binary palette. -/
noncomputable def PlaneInput.toLabelledBinaryCSPInput {l r : ℕ}
    (field : ExactFieldPresentation)
    (B C : Fin l → Fin r → field.K)
    (input : PlaneInput)
    (labels : Fin input.val.edges.length → Bool) :
    BinaryPlanarCSP.Statement.PlaneInput
      (twoBlockPresentation field B C) := by
  let h : input.val.Valid := Classical.choose input.property
  exact ⟨labelledBlockCSPRaw input.val h labels,
    labelledBlockCSPRaw_wellFormed field B C input.val h labels,
    labelledBlockCSPRaw_isPlane input.val h labels
      (Classical.choose_spec input.property)⟩

end SymPlGH.TwoSorted
