module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRoots
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinningReduction

/-!
# Component subcodes for graph-matrix inputs

Each edge occurrence is retained in the subcode of its unique
bounded-path component root. The local vertex alphabet contains
exactly the vertices of that component, including any isolated
vertex. This is a semantic finite-code construction; a costed public
TM2 component writer is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

variable {n : ℕ}

/-- Roots actually selected by the bounded path algorithm. -/
def activeComponentRoots (edges : List (Fin n × Fin n)) :
    Finset (Fin n) :=
  Finset.univ.image (edgeComponentRoot edges)

/-- The local vertex carrier of one selected root. -/
abbrev ComponentVertex (edges : List (Fin n × Fin n))
    (root : Fin n) :=
  { vertex : Fin n // edgeComponentRoot edges vertex = root }

/-- Every chosen root labels itself. -/
theorem edgeComponentRoot_idempotent
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    edgeComponentRoot edges (edgeComponentRoot edges vertex) =
      edgeComponentRoot edges vertex := by
  have hconnected :=
    SymPlGH.Algorithm.Pfaffian.componentRoot_connected
      (occurrenceSource edges) (occurrenceTarget edges)
      (List.ofFn (fun i : Fin edges.length => i))
      (List.ofFn (fun i : Fin n => i))
      (by intro i; simp) (by intro i; simp) vertex
  have hgraph :=
    (endpointConnection_iff_edgeConnection edges
      (edgeComponentRoot edges vertex) vertex).mp hconnected
  exact (edgeComponentRoot_eq_iff edges _ _).mpr hgraph

/-- Number local vertices in a selected component. -/
noncomputable def componentVertexEquivFin
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    ComponentVertex edges root ≃
      Fin (Fintype.card (ComponentVertex edges root)) :=
  Fintype.equivFin _

/-- Keep one occurrence if and only if its source belongs to this
component; the target then belongs to the same component. -/
noncomputable def componentEdge?
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (i : Fin edges.length) :
    Option (Fin (Fintype.card (ComponentVertex edges root)) ×
      Fin (Fintype.card (ComponentVertex edges root))) := by
  classical
  let source := occurrenceSource edges i
  let target := occurrenceTarget edges i
  if hsource : edgeComponentRoot edges source = root then
    let htarget : edgeComponentRoot edges target = root := by
      rw [← edgeComponentRoot_eq_on_occurrence edges i]
      exact hsource
    exact some (componentVertexEquivFin edges root ⟨source, hsource⟩,
      componentVertexEquivFin edges root ⟨target, htarget⟩)
  else
    exact none

/-- Ordered local edge occurrences; loops and parallel edges survive
as distinct list entries. -/
noncomputable def componentEdges
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    List (Fin (Fintype.card (ComponentVertex edges root)) ×
      Fin (Fintype.card (ComponentVertex edges root))) :=
  (List.ofFn (fun i : Fin edges.length => i)).filterMap
    (componentEdge? edges root)

/-- An edge occurrence in a component appears in its local list.
The proof uses the occurrence index, so multiplicities are retained. -/
theorem componentEdge_mem
    (edges : List (Fin n × Fin n)) (root : Fin n)
    (i : Fin edges.length)
    (hsource : edgeComponentRoot edges
      (occurrenceSource edges i) = root) :
    (componentVertexEquivFin edges root
        ⟨occurrenceSource edges i, hsource⟩,
      componentVertexEquivFin edges root
        ⟨occurrenceTarget edges i,
          (edgeComponentRoot_eq_on_occurrence edges i).symm.trans hsource⟩)
      ∈ componentEdges edges root := by
  unfold componentEdges
  apply List.mem_filterMap.mpr
  refine ⟨i, by simp, ?_⟩
  simp only [componentEdge?, dite_eq_left hsource]

private theorem componentEdge_mem_of_pair_mem
    (edges : List (Fin n × Fin n)) (root : Fin n)
    {a b : Fin n} (hmem : (a, b) ∈ edges)
    (ha : edgeComponentRoot edges a = root) :
    ∃ hb : edgeComponentRoot edges b = root,
      (componentVertexEquivFin edges root ⟨a, ha⟩,
        componentVertexEquivFin edges root ⟨b, hb⟩)
          ∈ componentEdges edges root := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
  simp only [List.get_eq_getElem] at hi
  have hsource : edgeComponentRoot edges
      (occurrenceSource edges i) = root := by
    simpa [occurrenceSource, hi] using ha
  have htarget : edgeComponentRoot edges b = root := by
    have h := (edgeComponentRoot_eq_on_occurrence edges i).symm.trans
      hsource
    simpa [occurrenceTarget, hi] using h
  refine ⟨htarget, ?_⟩
  simpa [occurrenceSource, occurrenceTarget, hi] using
    componentEdge_mem edges root i hsource

/-- A global connection inside a component maps to a connection of
the locally numbered component code. -/
private theorem componentConnection
    (edges : List (Fin n × Fin n))
    {a b : Fin n}
    (hab : Relation.EqvGen (EdgeAdjacent edges) a b) :
    ∀ (root : Fin n) (ha : edgeComponentRoot edges a = root),
      ∃ hb : edgeComponentRoot edges b = root,
        Relation.EqvGen (EdgeAdjacent (componentEdges edges root))
          (componentVertexEquivFin edges root ⟨a, ha⟩)
          (componentVertexEquivFin edges root ⟨b, hb⟩) := by
  induction hab with
  | rel a b hadj =>
      intro root ha
      rcases hadj with hforward | hreverse
      · obtain ⟨hb, hlocal⟩ :=
          componentEdge_mem_of_pair_mem edges root hforward ha
        exact ⟨hb, Relation.EqvGen.rel _ _ (Or.inl hlocal)⟩
      · have hba : edgeComponentRoot edges b =
            edgeComponentRoot edges a :=
          (edgeComponentRoot_eq_iff edges b a).mpr
            (Relation.EqvGen.rel _ _ (Or.inl hreverse))
        have hb : edgeComponentRoot edges b = root := hba.trans ha
        obtain ⟨ha', hlocal⟩ :=
          componentEdge_mem_of_pair_mem edges root hreverse hb
        have hstep : EdgeAdjacent (componentEdges edges root)
            (componentVertexEquivFin edges root ⟨b, hb⟩)
            (componentVertexEquivFin edges root ⟨a, ha'⟩) :=
          Or.inl hlocal
        exact ⟨hb, (Relation.EqvGen.rel _ _ hstep).symm⟩
  | refl a =>
      intro root ha
      exact ⟨ha, Relation.EqvGen.refl _⟩
  | symm a b hab ih =>
      intro root hb
      have hba : edgeComponentRoot edges b =
          edgeComponentRoot edges a :=
        (edgeComponentRoot_eq_iff edges b a).mpr
          hab.symm
      have ha : edgeComponentRoot edges a = root := hba.symm.trans hb
      obtain ⟨hb', hlocal⟩ := ih root ha
      exact ⟨ha, hlocal.symm⟩
  | trans a b c hab hbc ihab ihbc =>
      intro root ha
      obtain ⟨hb, hlocalAB⟩ := ihab root ha
      obtain ⟨hc, hlocalBC⟩ := ihbc root hb
      exact ⟨hc, Relation.EqvGen.trans _ _ _ hlocalAB hlocalBC⟩

/-- The local edge list is connected, even for a singleton isolated
vertex; loops and repeated occurrences retain their original order. -/
theorem componentEdges_connected
    (edges : List (Fin n × Fin n)) (root : Fin n) :
    EdgeConnected (componentEdges edges root) := by
  intro first last
  let e := componentVertexEquivFin edges root
  let a := e.symm first
  let b := e.symm last
  have hglobal : Relation.EqvGen (EdgeAdjacent edges) a.val b.val :=
    (edgeComponentRoot_eq_iff edges a.val b.val).mp
      (a.prop.trans b.prop.symm)
  obtain ⟨hb, hlocal⟩ := componentConnection edges hglobal root a.prop
  simpa [e, a, b] using hlocal

/-- A public graph code with exactly the component's local vertices
and occurrences. -/
noncomputable def componentCode
    (edges : List (Fin n × Fin n)) (root : Fin n) : Code :=
  ofEdges (Fintype.card (ComponentVertex edges root))
    (componentEdges edges root)

end SymPlGH.Problem.GraphMatrix
