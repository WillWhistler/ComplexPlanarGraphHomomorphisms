module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphPathSearch

/-!
# A total finite edge-incidence parity solver

Enumerate all vertices and edges. For each vertex, the first listed
vertex in its component is selected as root, using the bounded path
search to test connectivity. The same search supplies an explicit path
to that root. The rooted-walk solver then either returns edge toggles
or correctly reports that the parity equation is inconsistent.

This is a finite Lean function with proved semantics. Its compilation
to encoded TM2 programs with polynomial bit cost is a separate statement.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

universe u v
variable {V : Type u} {E : Type v}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (source target : E → V)

/-- Whether a candidate root has a bounded path to the vertex. -/
def componentRootPredicate (rows : List E)
    (vertex candidate : V) : Bool :=
  (pathTableAt source target rows candidate (Fintype.card V)
    vertex).isSome

/-- The first listed candidate in the vertex's component. -/
def componentRootSearch (rows : List E) (vertices : List V)
    (vertex : V) : Option V :=
  vertices.find? (componentRootPredicate source target rows vertex)

omit [Fintype E] [DecidableEq E] in
/-- The vertex itself passes its own component-root test. -/
theorem componentRootPredicate_self (rows : List E) (vertex : V) :
    componentRootPredicate source target rows vertex vertex = true := by
  exact (mem_pathTableReached
    (pathTableAt source target rows vertex (Fintype.card V))
    vertex).mp (root_mem_pathTableAt source target rows vertex
      (Fintype.card V))

omit [Fintype E] [DecidableEq E] in
/-- A complete vertex list makes the root search succeed. -/
theorem componentRootSearch_isSome
    (rows : List E) (vertices : List V)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    (vertex : V) :
    (componentRootSearch source target rows vertices vertex).isSome := by
  by_contra hnone
  have hsearch : componentRootSearch source target rows
      vertices vertex = none := by
    cases h : componentRootSearch source target rows
        vertices vertex with
    | none => rfl
    | some candidate => simp [h] at hnone
  have hfail := (List.find?_eq_none.mp hsearch)
    vertex (hvertices vertex)
  exact hfail (componentRootPredicate_self source target rows vertex)

/-- A total root selector from a complete vertex list. -/
def componentRoot (rows : List E) (vertices : List V)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    (vertex : V) : V :=
  (componentRootSearch source target rows vertices vertex).get
    (componentRootSearch_isSome source target rows vertices
      hvertices vertex)

omit [Fintype E] [DecidableEq E] in
/-- The selected root really has a bounded path to the vertex. -/
theorem componentRootPredicate_selected
    (rows : List E) (vertices : List V)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    (vertex : V) :
    componentRootPredicate source target rows vertex
      (componentRoot source target rows vertices hvertices vertex) = true := by
  let found := componentRootSearch source target rows vertices vertex
  have hsome : found.isSome :=
    componentRootSearch_isSome source target rows vertices
      hvertices vertex
  have hfound : found = some (found.get hsome) :=
    (Option.some_get hsome).symm
  have hselected := List.find?_some hfound
  exact hselected

omit [Fintype E] [DecidableEq E] in
/-- The selected root belongs to the vertex's graph component. -/
theorem componentRoot_connected
    (rows : List E) (vertices : List V)
    (hrows : ∀ row : E, row ∈ rows)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    (vertex : V) :
    Relation.EqvGen (EndpointStep source target)
      (componentRoot source target rows vertices hvertices vertex)
      vertex := by
  exact (pathTableAt_isSome_iff_connected
    source target rows hrows
    (componentRoot source target rows vertices hvertices vertex)
    vertex).mp (componentRootPredicate_selected
      source target rows vertices hvertices vertex)

omit [Fintype E] [DecidableEq E] in
/-- Connected targets give the same result for every root candidate. -/
theorem componentRootPredicate_eq_of_connected
    (rows : List E) (hrows : ∀ row : E, row ∈ rows)
    {first last : V}
    (hconnected : Relation.EqvGen
      (EndpointStep source target) first last)
    (candidate : V) :
    componentRootPredicate source target rows first candidate =
      componentRootPredicate source target rows last candidate := by
  apply Bool.eq_iff_iff.mpr
  rw [show componentRootPredicate source target rows first candidate = true ↔
      Relation.EqvGen (EndpointStep source target) candidate first from
        pathTableAt_isSome_iff_connected source target rows hrows
          candidate first]
  rw [show componentRootPredicate source target rows last candidate = true ↔
      Relation.EqvGen (EndpointStep source target) candidate last from
        pathTableAt_isSome_iff_connected source target rows hrows
          candidate last]
  constructor
  · intro hfirst
    exact Relation.EqvGen.trans _ _ _ hfirst hconnected
  · intro hlast
    exact Relation.EqvGen.trans _ _ _ hlast hconnected.symm

omit [Fintype E] [DecidableEq E] in
/-- The first listed root is constant throughout each graph component. -/
theorem componentRoot_eq_of_connected
    (rows : List E) (vertices : List V)
    (hrows : ∀ row : E, row ∈ rows)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    {first last : V}
    (hconnected : Relation.EqvGen
      (EndpointStep source target) first last) :
    componentRoot source target rows vertices hvertices first =
      componentRoot source target rows vertices hvertices last := by
  have hfound : componentRootSearch source target rows vertices first =
      componentRootSearch source target rows vertices last := by
    exact List.find?_congr rfl (fun candidate _ =>
      componentRootPredicate_eq_of_connected source target rows
        hrows hconnected candidate)
  cases hleft : componentRootSearch source target rows vertices first with
  | none =>
      have hsome := componentRootSearch_isSome source target
        rows vertices hvertices first
      simp [hleft] at hsome
  | some chosen =>
      have hright : componentRootSearch source target rows vertices last =
          some chosen := by
        rw [hleft] at hfound
        exact hfound.symm
      simp [componentRoot, hleft, hright]

omit [Fintype E] [DecidableEq E] in
/-- Every edge has the same selected root at both endpoints. -/
theorem componentRoot_eq_on_edge
    (rows : List E) (vertices : List V)
    (hrows : ∀ row : E, row ∈ rows)
    (hvertices : ∀ vertex : V, vertex ∈ vertices)
    (row : E) :
    componentRoot source target rows vertices hvertices
        (source row) =
      componentRoot source target rows vertices hvertices
        (target row) := by
  exact componentRoot_eq_of_connected source target rows vertices
    hrows hvertices
      (Relation.EqvGen.rel _ _ ⟨row, rfl, rfl⟩)

end SymPlGH.Algorithm.Pfaffian
