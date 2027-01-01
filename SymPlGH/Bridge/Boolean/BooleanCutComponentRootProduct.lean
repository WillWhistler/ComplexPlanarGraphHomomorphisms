module

public import SymPlGH.Bridge.Boolean.BooleanCutComponentRootCount
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Products over physically numbered component roots

The canonical fixed-root list enumerates each endpoint component
exactly once, in numeric vertex order. Any commutative product over
that list equals the corresponding quotient-component product. This
reindexing theorem is the semantic bridge for source-paid weighted
component evaluation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators
open SymPlGH.Algorithm.Pfaffian

variable {n m : ℕ} (source target : Fin m → Fin n)
    {K : Type*} [CommMonoid K]

/-- A product over the physical fixed-root indices is exactly the
product over endpoint components, for any root-indexed factor. -/
theorem fixedRootIndices_prod_eq_endpointComponents
    (factor : ℕ → K) :
    ((SymPlGH.Problem.GraphMatrix.fixedRootIndices
      (List.ofFn fun vertex : Fin n =>
        (finiteEndpointRoot source target vertex).val)).map
          factor).prod =
      ∏ component : EndpointComponent source target,
        factor ((endpointComponentEquivFixedRoot
          source target component).val.val) := by
  classical
  let roots := (List.ofFn fun vertex : Fin n => vertex).filter
    (fun vertex => decide
      (finiteEndpointRoot source target vertex = vertex))
  have hnodup : roots.Nodup :=
    List.Nodup.filter _
      (List.nodup_ofFn_ofInjective (fun _ _ h => h))
  have hset : roots.toFinset =
      Finset.univ.filter
        (fun vertex =>
          finiteEndpointRoot source target vertex = vertex) := by
    ext vertex
    simp [roots]
  rw [fixedRootIndices_of_endpointRoots]
  change ((roots.map Fin.val).map factor).prod = _
  rw [List.map_map]
  calc
    (roots.map (fun vertex => factor vertex.val)).prod =
        ∏ vertex ∈ roots.toFinset, factor vertex.val :=
      (List.prod_toFinset (fun vertex => factor vertex.val)
        hnodup).symm
    _ = ∏ root : {vertex : Fin n //
          finiteEndpointRoot source target vertex = vertex},
          factor root.val.val := by
        rw [hset]
        exact Finset.prod_subtype _ (by simp) _
    _ = ∏ component : EndpointComponent source target,
          factor ((endpointComponentEquivFixedRoot
            source target component).val.val) := by
        exact (Fintype.prod_equiv
          (endpointComponentEquivFixedRoot source target)
          (fun component =>
            factor ((endpointComponentEquivFixedRoot
              source target component).val.val))
          (fun root => factor root.val.val)
          (by intro component; rfl)).symm

end SymPlGH.Bridge
