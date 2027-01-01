module

public import SymPlGH.Problem.Checkerboard.CheckerboardCornerCappedPaths
public import SymPlGH.Problem.CycleFromTwoPaths

/-!
# The simple directed rim of a live black corner

The primal and dual paths share exactly their two original
chart midpoints. Their interior tree sites and their physical
track names are disjoint.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))
variable (black : colour.faceColour d = true)
variable (apart : Disjoint (source.checkerboardPrimalEdges state.2) (source.checkerboardDualEdges state.2))

abbrev q_checkerboardLiveCornerRim := current.rotationPermutation valid
abbrev f_checkerboardLiveCornerRim := @q_checkerboardLiveCornerRim current valid * current.pairingPermutation valid
abbrev previous_checkerboardLiveCornerRim (d : Fin current.dartCount) := (@f_checkerboardLiveCornerRim current valid).symm d
abbrev primalComponent (d : Fin current.dartCount) : OrbitQuotient (@q_checkerboardLiveCornerRim current valid) :=
  ⟦current.pairing (previous_checkerboardLiveCornerRim (valid := valid) d)⟧
abbrev dualComponent (d : Fin current.dartCount) : OrbitQuotient (@f_checkerboardLiveCornerRim current valid) := ⟦d⟧

abbrev CheckerboardLiveCornerRim.S (d : Fin current.dartCount) := checkerboardLiveVertexTree (well := well) origin state.2
  (primalComponent (valid := valid) d)
open CheckerboardLiveCornerRim
abbrev CheckerboardLiveCornerRim.T (colour : (current.componentPermutationSystem valid).CheckerboardColouring) (d : Fin current.dartCount) :=
  checkerboardLiveFaceTree (well := well) origin colour state.2 (dualComponent (valid := valid) d)

include apart in
theorem treeSites_disjoint :
    Disjoint (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices
      (T (well := well) (origin := origin) (state := state) colour d).vertices := by
  apply Set.disjoint_left.mpr
  intro x primal dual
  have left := checkerboardPrimalSteinerTree_point_shape
    (source.checkerboardPrimalEdges state.2)
    (checkerboardLiveVertexTerminals (well := well) origin (primalComponent (valid := valid) d)) x primal
  have right := checkerboardDualSteinerTree_point_shape
    (source.checkerboardDualEdges state.2)
    (checkerboardLiveFaceTerminals (well := well) origin colour (dualComponent (valid := valid) d)) x dual
  rcases x with v | e | f_checkerboardLiveCornerRim
  · exact right
  · exact Set.disjoint_left.mp apart left right
  · exact left

/-- The live corner rim visits both literal capped paths in order.
Its only common chart vertices become the two splice points of
the cycle. -/
def rimCycle : DirectedSimpleCycle (source.checkerboardTrackGraph well) := by
  let P := routes.primalCapped read mate
  let Q := routes.dualCapped read mate black
  refine DirectedSimpleCycle.ofOppositePaths P Q (by omega) (by omega)
    ((routes.primalCapped_finish read mate).trans (routes.dualCapped_start read mate black).symm)
    ((routes.dualCapped_finish read mate black).trans (routes.primalCapped_start read mate).symm) ?_ ?_
  · intro i j same
    rcases routes.primalCapped_beforeLast read mate i with first | insideP <;>
      rcases routes.dualCapped_beforeLast read mate black j with second | insideQ
    · exact cornerMidpoints_distinct read colour mate d (first.symm.trans (same.trans second))
    · apply (retainedMidpoint_off_trees (colour := colour) read d (previous_checkerboardLiveCornerRim (valid := valid) d)).2
      have exactPoint : Q.vertex j.castSucc = source.checkerboardMidpoint well (origin (previous_checkerboardLiveCornerRim (valid := valid) d)) :=
        same.symm.trans first
      exact Eq.mp (congrArg (fun x => x ∈ (T (well := well) (origin := origin) (state := state) colour d).vertices)
        exactPoint) insideQ
    · apply (retainedMidpoint_off_trees (colour := colour) read d d).1
      have exactPoint : P.vertex i.castSucc = source.checkerboardMidpoint well (origin d) := same.trans second
      exact Eq.mp (congrArg (fun x => x ∈ (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices)
        exactPoint) insideP
    · exact Set.disjoint_left.mp (treeSites_disjoint (d := d) (colour := colour) apart) insideP (same.symm ▸ insideQ)
  · intro i j same
    obtain ⟨a,atA⟩ := (routes.primalCapped_step_mem read mate i).2
    obtain ⟨b,atB⟩ := (routes.dualCapped_step_mem read mate black j).2
    exact Sum.inl_ne_inr (atA.symm.trans (same.trans atB))

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
