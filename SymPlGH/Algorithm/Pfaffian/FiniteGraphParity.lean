module

public import Mathlib

/-!
# Parity equations on a finite connected multigraph

An edge contributes to the parity at each of its two endpoints. Loops
contribute twice and hence vanish over `ZMod 2`. If the endpoint relation
connects all vertices, the image of the edge-incidence map is exactly
the vectors whose coordinate sum is zero. This will serve as the finite
linear-algebra part of a Kasteleyn face-orientation construction.

The connection hypothesis is explicit: this module has no claim that
the dual of a particular rotation system is connected.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Matrix
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A labelled edge gives a generating step between its endpoints. -/
def EndpointStep
    (source target : E → V) (first second : V) : Prop :=
  ∃ row, source row = first ∧ target row = second

/-- The incidence matrix over characteristic two. A loop column is zero. -/
def endpointIncidence
    (source target : E → V) :
    Matrix V E (ZMod 2) :=
  fun vertex row =>
    (if source row = vertex then 1 else 0) +
      (if target row = vertex then 1 else 0)

/-- The edge-toggle linear map, with one parity bit for each vertex. -/
def edgeParityMap
    (source target : E → V) :
    (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  (endpointIncidence source target).mulVecLin

/-- A unit parity vector supported at one vertex. -/
def vertexUnit (vertex : V) : V → ZMod 2 :=
  Pi.single vertex 1

omit [Fintype V] [Fintype E] in
private theorem incidence_col_eq_pair
    (source target : E → V) (row : E) :
    (endpointIncidence source target).col row =
      vertexUnit (source row) + vertexUnit (target row) := by
  ext vertex
  simp [endpointIncidence, vertexUnit, Matrix.col_apply,
    Pi.single_apply, eq_comm]

omit [Fintype V] in
private theorem pair_mem_range
    (source target : E → V) (row : E) :
    vertexUnit (source row) + vertexUnit (target row) ∈
      LinearMap.range (edgeParityMap source target) := by
  rw [← incidence_col_eq_pair source target row]
  rw [edgeParityMap, Matrix.range_mulVecLin]
  exact Submodule.subset_span ⟨row, rfl⟩

omit [Fintype V] in
/-- The image contains the pair vector for any two vertices joined by
an endpoint walk. Parallel edge labels and loops are permitted. -/
theorem pair_mem_edgeParityRange_of_connected
    (source target : E → V)
    {first second : V}
    (hwalk : Relation.EqvGen
      (EndpointStep source target) first second) :
    vertexUnit first + vertexUnit second ∈
      LinearMap.range (edgeParityMap source target) := by
  induction hwalk with
  | rel first second hstep =>
      obtain ⟨row, hs, ht⟩ := hstep
      subst first
      subst second
      exact pair_mem_range source target row
  | refl vertex =>
      have hzero : vertexUnit vertex + vertexUnit vertex = 0 := by
        ext other
        exact CharTwo.add_self_eq_zero _
      rw [hzero]
      exact Submodule.zero_mem _
  | symm first second _ ih =>
      simpa only [add_comm] using ih
  | trans first middle last _ _ ih₁ ih₂ =>
      have hsum := Submodule.add_mem
        (LinearMap.range (edgeParityMap source target)) ih₁ ih₂
      have hcancel :
          (vertexUnit first + vertexUnit middle) +
            (vertexUnit middle + vertexUnit last) =
          vertexUnit first + vertexUnit last := by
        ext other
        simp only [Pi.add_apply]
        calc
          (vertexUnit first other + vertexUnit middle other) +
              (vertexUnit middle other + vertexUnit last other) =
            vertexUnit first other +
              (vertexUnit middle other + vertexUnit middle other) +
              vertexUnit last other := by abel
          _ = vertexUnit first other + vertexUnit last other := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      rwa [hcancel] at hsum

end
end SymPlGH.Algorithm.Pfaffian
