module

public import SymPlGH.Bridge.Numeric.NumericUndirectedComponentRootProgram
public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentRootListProgram

/-!
# Least-root count for a finite endpoint graph

For a finite labelled multigraph, the canonical bounded-path root is
constant on each endpoint component and is itself a fixed point.
The physically filtered self-root row therefore has exactly one item
per endpoint component, including isolated vertices and the empty
graph.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical
open SymPlGH.Algorithm.Pfaffian

variable {n m : ℕ} (source target : Fin m → Fin n)

/-- The least bounded-path root of one vertex in a numbered endpoint graph. -/
noncomputable def finiteEndpointRoot
    (vertex : Fin n) : Fin n :=
  componentRoot source target (List.finRange m) (List.finRange n)
    (by intro candidate; simp) vertex

/-- Every vertex is connected to its canonical least root. -/
theorem finiteEndpointRoot_connected (vertex : Fin n) :
    Relation.EqvGen (EndpointStep source target)
      (finiteEndpointRoot source target vertex) vertex :=
  componentRoot_connected source target
    (List.finRange m) (List.finRange n)
    (by intro row; simp) (by intro candidate; simp) vertex

/-- Connected vertices have the same canonical least root. -/
theorem finiteEndpointRoot_eq_of_connected
    {first last : Fin n}
    (hconnected : Relation.EqvGen
      (EndpointStep source target) first last) :
    finiteEndpointRoot source target first =
      finiteEndpointRoot source target last :=
  componentRoot_eq_of_connected source target
    (List.finRange m) (List.finRange n)
    (by intro row; simp) (by intro candidate; simp) hconnected

theorem finiteEndpointRoot_idempotent (vertex : Fin n) :
    finiteEndpointRoot source target
      (finiteEndpointRoot source target vertex) =
        finiteEndpointRoot source target vertex :=
  finiteEndpointRoot_eq_of_connected source target
    (finiteEndpointRoot_connected source target vertex)

/-- For a fixed canonical root, equality of numeric roots is
equivalent to equality of endpoint components. -/
theorem finiteEndpointRoot_eq_iff_component_eq
    (root vertex : Fin n)
    (hroot : finiteEndpointRoot source target root = root) :
    finiteEndpointRoot source target vertex = root ↔
      endpointComponent source target vertex =
        endpointComponent source target root := by
  constructor
  · intro heq
    have hconnected := finiteEndpointRoot_connected
      source target vertex
    have hcomponent : endpointComponent source target
        (finiteEndpointRoot source target vertex) =
          endpointComponent source target vertex :=
      Quotient.sound hconnected
    rw [heq] at hcomponent
    exact hcomponent.symm
  · intro hcomponent
    have hconnected : Relation.EqvGen
        (EndpointStep source target) vertex root :=
      Quotient.exact hcomponent
    exact (finiteEndpointRoot_eq_of_connected
      source target hconnected).trans hroot

/-- The quotient of endpoint connectivity is equivalent to the
fixed points of the canonical bounded-path root. -/
noncomputable def endpointComponentEquivFixedRoot :
    EndpointComponent source target ≃
      {root : Fin n // finiteEndpointRoot source target root = root} where
  toFun component :=
    ⟨finiteEndpointRoot source target (Quotient.out component),
      finiteEndpointRoot_idempotent source target _⟩
  invFun root := endpointComponent source target root.val
  left_inv component := by
    let vertex := Quotient.out component
    have hconnected := finiteEndpointRoot_connected source target vertex
    have hquot : endpointComponent source target
        (finiteEndpointRoot source target vertex) =
          endpointComponent source target vertex :=
      Quotient.sound hconnected
    exact hquot.trans (Quotient.out_eq component)
  right_inv root := by
    apply Subtype.ext
    have hquot :
        (Quotient.mk (Relation.EqvGen.setoid
          (EndpointStep source target))
          (Quotient.out (endpointComponent source target root.val)) :
          EndpointComponent source target) =
        endpointComponent source target root.val :=
      Quotient.out_eq _
    have hconnected : Relation.EqvGen
        (EndpointStep source target)
        (Quotient.out (endpointComponent source target root.val))
        root.val := Quotient.exact hquot
    exact (finiteEndpointRoot_eq_of_connected source target
      hconnected).trans root.property

/-- The fixed root selected for a component belongs to that
component. -/
theorem endpointComponentEquivFixedRoot_component
    (component : EndpointComponent source target) :
    endpointComponent source target
      (endpointComponentEquivFixedRoot source target component).val =
        component := by
  exact (endpointComponentEquivFixedRoot source target).left_inv component

/-- The numeric fixed-root list is the finite root subtype in
declared vertex order. -/
theorem fixedRootIndices_of_endpointRoots :
    SymPlGH.Problem.GraphMatrix.fixedRootIndices
        (List.ofFn fun vertex : Fin n =>
          (finiteEndpointRoot source target vertex).val) =
      ((List.ofFn fun vertex : Fin n => vertex).filter
        (fun vertex => decide
          (finiteEndpointRoot source target vertex = vertex))).map
            Fin.val := by
  simp only [SymPlGH.Problem.GraphMatrix.fixedRootIndices,
    List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn]
  have hpair :
      List.ofFn (fun vertex : Fin n =>
        (vertex.val, (finiteEndpointRoot source target vertex).val)) =
      (List.ofFn (fun vertex : Fin n => vertex)).map
        (fun vertex =>
          (vertex.val, (finiteEndpointRoot source target vertex).val)) := by
    rw [List.map_ofFn]
    rfl
  simp only [Fin.cast] at *
  rw [hpair]
  simp only [List.filter_map, List.map_map, Fin.ext_iff]
  change (List.filter
      (fun vertex : Fin n => decide
        (vertex.val = (finiteEndpointRoot source target vertex).val))
      (List.ofFn fun vertex : Fin n => vertex)).map Fin.val =
    (List.filter
      (fun vertex : Fin n => decide
        ((finiteEndpointRoot source target vertex).val = vertex.val))
      (List.ofFn fun vertex : Fin n => vertex)).map Fin.val
  have hp : (fun vertex : Fin n => decide
        (vertex.val = (finiteEndpointRoot source target vertex).val)) =
      (fun vertex : Fin n => decide
        ((finiteEndpointRoot source target vertex).val = vertex.val)) := by
    funext vertex
    simp [eq_comm]
  rw [hp]

end SymPlGH.Bridge
