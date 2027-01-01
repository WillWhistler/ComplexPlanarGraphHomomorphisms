module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphParity
/-!
# Rank of a finite multigraph cut map

The vertex-to-edge cut map is the transpose of the edge-to-vertex
incidence matrix. Matrix rank is unchanged by transpose. Thus a
connected nonempty labelled multigraph has cut-space dimension one
less than its vertex count, including loops and parallel rows.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Matrix
open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A mod-two bit on each vertex induces a cut vector on labelled
edges. This is the transpose of `edgeParityMap`. -/
def endpointCutMap (source target : E → V) :
    (V → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
  (endpointIncidence source target).transpose.mulVecLin

omit [Fintype E] in
/-- An edge crosses the cut exactly when its endpoint bits differ. -/
theorem endpointCutMap_apply
    (source target : E → V)
    (vertexBit : V → ZMod 2) (row : E) :
    endpointCutMap source target vertexBit row =
      vertexBit (source row) + vertexBit (target row) := by
  change (∑ vertex,
    (endpointIncidence source target) vertex row * vertexBit vertex) = _
  simp only [endpointIncidence, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib]
  simp

/-- The cut and incidence maps have equal rank for every finite
labelled multigraph. -/
theorem finrank_endpointCutRange_eq_incidenceRange
    (source target : E → V) :
    Module.finrank (ZMod 2) (LinearMap.range (endpointCutMap source target)) =
      Module.finrank (ZMod 2)
        (LinearMap.range (edgeParityMap source target)) := by
  change Module.finrank (ZMod 2) (LinearMap.range (endpointIncidence source target).transpose.mulVecLin) =
    Module.finrank (ZMod 2) (LinearMap.range (endpointIncidence source target).mulVecLin)
  rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
  exact Matrix.rank_transpose _

end
end SymPlGH.Algorithm.Pfaffian
