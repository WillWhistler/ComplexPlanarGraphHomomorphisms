module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSupportBlocks
public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentPathSolver

/-!
# Executable roots of graph-code components

The finite path-table algorithm assigns each vertex the first vertex
in its undirected connected component. The input edge index type
retains parallel occurrences and loops. This is a finite executable
algorithm with semantic correctness; its public TM2 cost and the
component subcode writer are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Algorithm.Pfaffian

variable {n : ℕ}

/-- Endpoints of an edge occurrence in an ordered graph code. -/
def occurrenceSource (edges : List (Fin n × Fin n))
    (i : Fin edges.length) : Fin n := edges[i].1

/-- The target of an edge occurrence. -/
def occurrenceTarget (edges : List (Fin n × Fin n))
    (i : Fin edges.length) : Fin n := edges[i].2

private theorem all_occurrences (edges : List (Fin n × Fin n))
    (i : Fin edges.length) :
    i ∈ List.ofFn (fun j : Fin edges.length => j) := by simp

theorem all_vertices (i : Fin n) :
    i ∈ List.ofFn (fun j : Fin n => j) := by simp

/-- The chosen component root is computed by bounded path searches
on the finite edge-occurrence list. -/
def edgeComponentRoot (edges : List (Fin n × Fin n))
    (vertex : Fin n) : Fin n :=
  componentRoot (occurrenceSource edges) (occurrenceTarget edges)
    (List.ofFn (fun j : Fin edges.length => j))
    (List.ofFn (fun j : Fin n => j)) all_vertices vertex

private theorem endpointStep_of_mem
    (edges : List (Fin n × Fin n)) {a b : Fin n}
    (h : (a, b) ∈ edges) :
    EndpointStep (occurrenceSource edges) (occurrenceTarget edges)
      a b := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp h
  exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩

private theorem mem_of_endpointStep
    (edges : List (Fin n × Fin n)) {a b : Fin n}
    (h : EndpointStep (occurrenceSource edges)
      (occurrenceTarget edges) a b) :
    (a, b) ∈ edges := by
  obtain ⟨i, hsource, htarget⟩ := h
  have hget : edges[i] = (a, b) := by
    apply Prod.ext <;> assumption
  exact List.mem_iff_get.mpr ⟨i, hget⟩

/-- The path solver's generated relation is exactly the undirected
connectedness relation used by graph-matrix support blocks. -/
theorem endpointConnection_iff_edgeConnection
    (edges : List (Fin n × Fin n)) (a b : Fin n) :
    Relation.EqvGen
        (EndpointStep (occurrenceSource edges)
          (occurrenceTarget edges)) a b ↔
      Relation.EqvGen (EdgeAdjacent edges) a b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
        exact Relation.EqvGen.rel _ _
          (Or.inl (mem_of_endpointStep edges h))
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ihab ihbc =>
        exact Relation.EqvGen.trans _ _ _ ihab ihbc
  · intro h
    induction h with
    | rel a b h =>
        rcases h with h | h
        · exact Relation.EqvGen.rel _ _ (endpointStep_of_mem edges h)
        · exact (Relation.EqvGen.rel _ _
            (endpointStep_of_mem edges h)).symm
    | refl a => exact Relation.EqvGen.refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ihab ihbc =>
        exact Relation.EqvGen.trans _ _ _ ihab ihbc

/-- The root label is a canonical finite component identifier. -/
theorem edgeComponentRoot_eq_iff
    (edges : List (Fin n × Fin n)) (a b : Fin n) :
    edgeComponentRoot edges a = edgeComponentRoot edges b ↔
      Relation.EqvGen (EdgeAdjacent edges) a b := by
  let source := occurrenceSource edges
  let target := occurrenceTarget edges
  let rows := List.ofFn (fun j : Fin edges.length => j)
  let vertices := List.ofFn (fun j : Fin n => j)
  constructor
  · intro heq
    have ha := componentRoot_connected source target rows vertices
      (all_occurrences edges) all_vertices a
    have hb := componentRoot_connected source target rows vertices
      (all_occurrences edges) all_vertices b
    change Relation.EqvGen (EndpointStep source target)
      (edgeComponentRoot edges a) a at ha
    change Relation.EqvGen (EndpointStep source target)
      (edgeComponentRoot edges b) b at hb
    have hab : Relation.EqvGen (EndpointStep source target) a b :=
      Relation.EqvGen.trans _ _ _ ha.symm (heq ▸ hb)
    exact (endpointConnection_iff_edgeConnection edges a b).mp hab
  · intro hab
    exact componentRoot_eq_of_connected source target rows vertices
      (all_occurrences edges) all_vertices
      ((endpointConnection_iff_edgeConnection edges a b).mpr hab)

/-- Every stored edge occurrence stays inside one canonical component. -/
theorem edgeComponentRoot_eq_on_occurrence
    (edges : List (Fin n × Fin n)) (i : Fin edges.length) :
    edgeComponentRoot edges (occurrenceSource edges i) =
      edgeComponentRoot edges (occurrenceTarget edges i) := by
  exact componentRoot_eq_on_edge
    (occurrenceSource edges) (occurrenceTarget edges)
    (List.ofFn (fun j : Fin edges.length => j))
    (List.ofFn (fun j : Fin n => j))
    (all_occurrences edges) all_vertices i

end SymPlGH.Problem.GraphMatrix
