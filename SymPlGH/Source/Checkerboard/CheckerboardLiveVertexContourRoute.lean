module

public import SymPlGH.Source.Checkerboard.CheckerboardSteinerContourRoute
public import SymPlGH.Source.Checkerboard.CheckerboardLiveContourPorts

/-!
# The exact ordered route between consecutive live vertex spokes

The current rotation identifies the endpoint. The printed
forest read gives its original marked contour and hence every
original half-edge crossed on the way.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable (read : source.CheckerboardForestRead well state current valid origin)

abbrev CheckerboardLiveVertexContourRoute.p := source.rotationPermutation well
open CheckerboardLiveVertexContourRoute
abbrev CheckerboardLiveVertexContourRoute.q := current.rotationPermutation valid

include read in
/-- The marked segment from a live vertex flag to its current
successor gives the actual ordered original primal route. -/
theorem CheckerboardForestRead.exists_liveVertexRoute (incoming : Fin current.dartCount) :
    let v : OrbitQuotient (@q current valid) := ⟦incoming⟧
    Nonempty (CheckerboardContourRoute well (@p source well)
      (checkerboardLiveVertexEdges (well := well) origin state.2 v)
      (checkerboardLiveVertexPorts well valid origin state.2 v)
      (origin incoming) (origin (current.rotation incoming))) := by
  let v : OrbitQuotient (@q current valid) := ⟦incoming⟧
  let fibre := {d // (⟦d⟧ : OrbitQuotient (@q current valid)) = v}
  let mark := origin ∘ (Subtype.val : fibre → Fin current.dartCount)
  let start : fibre := ⟨incoming,rfl⟩
  let target := orbitFibreRotation (@q current valid) v start
  let full := source.checkerboardPrimalEdges state.2
  have sets : checkerboardLiveVertexTerminals (well := well) origin v =
      Set.range (fun d : fibre => (⟦mark d⟧ : OrbitQuotient (@p source well))) := by
    ext x
    constructor
    · rintro ⟨d,before,rfl⟩
      exact ⟨⟨d,before⟩,rfl⟩
    · rintro ⟨d,rfl⟩
      exact ⟨d.val,d.prop,rfl⟩
  have plan := read.liveVertex_firstReturn v start
  obtain ⟨length,positive,finish,avoid⟩ := plan
  have connected (d e : fibre) :=
    (read.primal.reads d.val e.val).mp (Quotient.exact (d.prop.trans e.prop.symm))
  have route := checkerboardSteinerContour_exists_route well (@p source well) full mark read.primal.forest connected
    (fun d hit => read.contours.fresh d.val (Or.inl hit)) start target (by
      rw [← sets]
      exact ⟨length,positive,finish,fun n pos early ⟨d,same⟩ => avoid n pos early d same.symm⟩)
  rw [← sets] at route
  exact route

end SymPlGH.Source.MapCode
