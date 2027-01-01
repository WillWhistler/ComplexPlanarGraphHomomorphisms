module

public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerRoutes
public import SymPlGH.Problem.Checkerboard.CheckerboardLiveCornerMidpoint

/-!
# Add the four actual spokes of a live black corner

The two paths now run between the same two original chart
midpoints in opposite directions. The original tree paths are
unchanged between their caps.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring} {d : Fin current.dartCount}
variable (routes : CheckerboardLiveCornerRoutes well valid origin colour state.2 d)
variable (read : source.CheckerboardForestRead well state current valid origin)
variable (mate : ∀ a, origin (current.pairing a) = source.pairing (origin a))

abbrev q_checkerboardCornerCappedPaths := current.rotationPermutation valid
abbrev f_checkerboardCornerCappedPaths := @q_checkerboardCornerCappedPaths current valid * current.pairingPermutation valid
abbrev previous_checkerboardCornerCappedPaths (d : Fin current.dartCount) := (@f_checkerboardCornerCappedPaths current valid).symm d
abbrev CheckerboardCornerCappedPaths.previousMate (d : Fin current.dartCount) := current.pairing (previous_checkerboardCornerCappedPaths (valid := valid) d)
open CheckerboardCornerCappedPaths
abbrev CheckerboardCornerCappedPaths.lower (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin (previous_checkerboardCornerCappedPaths (valid := valid) d))
abbrev CheckerboardCornerCappedPaths.upper (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)
abbrev CheckerboardCornerCappedPaths.S (d : Fin current.dartCount) := checkerboardLiveVertexTree (well := well) origin state.2
  (⟦previousMate (valid := valid) d⟧ : OrbitQuotient (@q_checkerboardCornerCappedPaths current valid))
abbrev CheckerboardCornerCappedPaths.T (colour : (current.componentPermutationSystem valid).CheckerboardColouring) (d : Fin current.dartCount) :=
  checkerboardLiveFaceTree (well := well) origin colour state.2 (⟦d⟧ : OrbitQuotient (@f_checkerboardCornerCappedPaths current valid))

/-- The two original half-edge caps extend the primal tree path
from the previous live midpoint to the named live midpoint. -/
def primalCapped : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.primal.count+2) :=
  (routes.primalPath read).withEndDarts
    (lower (well := well) (valid := valid) (origin := origin) d) (upper (well := well) (origin := origin) d)
    (checkerboardTrackPrimalDart (origin (previousMate (valid := valid) d)))
    (checkerboardTrackVertexDart (origin d))
    (cornerMidpoints_distinct read colour mate d)
    (fun i equal => (retainedMidpoint_off_trees (colour := colour) read d (previous_checkerboardCornerCappedPaths (valid := valid) d)).1
      (by
        change lower (well := well) (valid := valid) (origin := origin) d ∈
          (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices
        rw [equal]
        exact routes.primalPath_vertex_mem read i))
    (fun i equal => (retainedMidpoint_off_trees (colour := colour) read d d).1
      (by
        change upper (well := well) (origin := origin) d ∈
          (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices
        rw [equal]
        exact routes.primalPath_vertex_mem read i))
    (by
      change (source.checkerboardMidpoint well (origin (previousMate (valid := valid) d)),_) =
        (lower (well := well) (valid := valid) (origin := origin) d,(routes.primalPath read).vertex 0)
      rw [primalPath,CheckerboardContourRoute.primalTrackPath_start]
      unfold previousMate
      rw [mate,source.checkerboardMidpoint_mate]
      rfl)
    (by
      rw [primalPath,CheckerboardContourRoute.primalTrackPath_finish]
      rfl)

/-- The two original black-side caps extend the dual tree path
back from the named midpoint to the previous one. -/
def dualCapped (black : colour.faceColour d = true) :
    NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*routes.dual.count+2) :=
  (routes.dualPath read).withEndDarts
    (upper (well := well) (origin := origin) d) (lower (well := well) (valid := valid) (origin := origin) d)
    (checkerboardTrackDualDart (origin d)) (checkerboardTrackFaceDart (origin (previous_checkerboardCornerCappedPaths (valid := valid) d)))
    (cornerMidpoints_distinct read colour mate d).symm
    (fun i equal => (retainedMidpoint_off_trees (colour := colour) read d d).2
      (by
        change upper (well := well) (origin := origin) d ∈
          (T (well := well) (origin := origin) (state := state) colour d).vertices
        rw [equal]
        exact routes.dualPath_vertex_mem read black i))
    (fun i equal => (retainedMidpoint_off_trees (colour := colour) read d (previous_checkerboardCornerCappedPaths (valid := valid) d)).2
      (by
        change lower (well := well) (valid := valid) (origin := origin) d ∈
          (T (well := well) (origin := origin) (state := state) colour d).vertices
        rw [equal]
        exact routes.dualPath_vertex_mem read black i))
    (by rw [dualPath,CheckerboardContourRoute.dualTrackPath_start]; rfl)
    (by rw [dualPath,CheckerboardContourRoute.dualTrackPath_finish]; rfl)

/-- The capped primal path starts at the lower corner point. -/
theorem primalCapped_start : (routes.primalCapped read mate).vertex 0 = lower (well := well)
    (valid := valid) (origin := origin) d := rfl

/-- The capped primal path ends at the upper corner point. -/
theorem primalCapped_finish :
    (routes.primalCapped read mate).vertex (Fin.last (2*routes.primal.count+2)) = upper (well := well) (origin := origin) d :=
  NumberedOccurrencePath.withEndDarts_finish _ _ _ _ _ _ _ _ _ _

/-- The dual capped path starts at the upper corner point. -/
theorem dualCapped_start (black : colour.faceColour d = true) :
    (routes.dualCapped read mate black).vertex 0 = upper (well := well) (origin := origin) d := rfl

/-- The dual capped path ends at the lower corner point. -/
theorem dualCapped_finish (black : colour.faceColour d = true) :
    (routes.dualCapped read mate black).vertex (Fin.last (2*routes.dual.count+2)) =
      lower (well := well) (valid := valid) (origin := origin) d :=
  NumberedOccurrencePath.withEndDarts_finish _ _ _ _ _ _ _ _ _ _

/-- Before its last step, every vertex of the capped primal path is the lower vertex of `d` or an
    interior vertex of the primal route. -/
theorem primalCapped_beforeLast (i : Fin (2*routes.primal.count+2)) :
    (routes.primalCapped read mate).vertex i.castSucc = lower (well := well) (valid := valid) (origin := origin) d ∨
    (routes.primalCapped read mate).vertex i.castSucc ∈ (S (well := well) (valid := valid) (origin := origin) (state := state) d).vertices := by
  have point : (routes.primalCapped read mate).vertex i.castSucc = lower (well := well) (valid := valid) (origin := origin) d ∨
      ∃ j : Fin (2*routes.primal.count+1),
        (routes.primalCapped read mate).vertex i.castSucc = (routes.primalPath read).vertex j :=
    NumberedOccurrencePath.withEndDarts_beforeLast _ _ _ _ _ _ _ _ _ _ i
  exact point.imp id (fun ⟨j,address⟩ => address.symm ▸ routes.primalPath_vertex_mem read j)

/-- Before its last step, every vertex of the capped dual path is the upper vertex of `d` or an
    interior vertex of the dual route. -/
theorem dualCapped_beforeLast (black : colour.faceColour d = true) (i : Fin (2*routes.dual.count+2)) :
    (routes.dualCapped read mate black).vertex i.castSucc = upper (well := well) (origin := origin) d ∨
    (routes.dualCapped read mate black).vertex i.castSucc ∈ (T (well := well) (origin := origin) (state := state) colour d).vertices := by
  have point : (routes.dualCapped read mate black).vertex i.castSucc = upper (well := well) (origin := origin) d ∨
      ∃ j : Fin (2*routes.dual.count+1),
        (routes.dualCapped read mate black).vertex i.castSucc = (routes.dualPath read).vertex j :=
    NumberedOccurrencePath.withEndDarts_beforeLast _ _ _ _ _ _ _ _ _ _ i
  exact point.imp id (fun ⟨j,address⟩ => address.symm ▸ routes.dualPath_vertex_mem read black j)

/-- The steps of the capped primal path are edges. -/
theorem primalCapped_step_mem (i : Fin (2*routes.primal.count+2)) :
    let live := checkerboardLiveTrackGraph (well := well) origin colour state.2
    ((routes.primalCapped read mate).step i).1 ∈ live.edges ∧
      ∃ a, ((routes.primalCapped read mate).step i).1 = Sum.inl a := by
  let live := checkerboardLiveTrackGraph (well := well) origin colour state.2
  apply NumberedOccurrencePath.withEndDarts_step_mem _ _ _ _ _ _ _ _ _ _
    {arc | arc ∈ live.edges ∧ ∃ a, arc = Sum.inl a} ?_ ?_ ?_ i
  · exact ⟨(checkerboardLiveTrackGraph_chart (well := well) origin colour state.2 (previousMate (valid := valid) d)).1,⟨_,rfl⟩⟩
  · exact ⟨(checkerboardLiveTrackGraph_chart (well := well) origin colour state.2 d).1,⟨_,rfl⟩⟩
  · intro j
    have used := routes.primalPath_step_mem read j
    refine ⟨Or.inr (Or.inl ⟨(⟦previousMate (valid := valid) d⟧ : OrbitQuotient (@q_checkerboardCornerCappedPaths current valid)),used⟩),?_⟩
    generalize h : ((routes.primalPath read).step j).1 = arc at used ⊢
    rcases arc with a | a
    · exact ⟨a,rfl⟩
    · exact False.elim used

/-- The steps of the capped dual path are edges. -/
theorem dualCapped_step_mem (black : colour.faceColour d = true) (i : Fin (2*routes.dual.count+2)) :
    let live := checkerboardLiveTrackGraph (well := well) origin colour state.2
    ((routes.dualCapped read mate black).step i).1 ∈ live.edges ∧
      ∃ a, ((routes.dualCapped read mate black).step i).1 = Sum.inr a := by
  let live := checkerboardLiveTrackGraph (well := well) origin colour state.2
  apply NumberedOccurrencePath.withEndDarts_step_mem _ _ _ _ _ _ _ _ _ _
    {arc | arc ∈ live.edges ∧ ∃ a, arc = Sum.inr a} ?_ ?_ ?_ i
  · exact ⟨(checkerboardLiveBlackCornerMidpoint_kept (well := well) origin colour state.2 d black 0).2,⟨_,rfl⟩⟩
  · exact ⟨(checkerboardLiveBlackCornerMidpoint_kept (well := well) origin colour state.2 d black 1).1,⟨_,rfl⟩⟩
  · intro j
    have used := routes.dualPath_step_mem read j
    refine ⟨Or.inr (Or.inr ⟨(⟦d⟧ : OrbitQuotient (@f_checkerboardCornerCappedPaths current valid)),used⟩),?_⟩
    generalize h : ((routes.dualPath read).step j).1 = arc at used ⊢
    rcases arc with a | a
    · exact False.elim used
    · exact ⟨a,rfl⟩

end SymPlGH.Source.MapCode.CheckerboardLiveCornerRoutes
