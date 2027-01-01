module

public import SymPlGH.Problem.Checkerboard.CheckerboardContourTrackPaths
public import SymPlGH.Problem.OccurrencePathEnds

/-!
# Cap a retained primal contour at its two original chart midpoints

The two active flags belong to different original physical edges.
Their midpoints do not occur in the trimmed forest path. The caps
retain the named primal half-edges without adding any new sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode.CheckerboardContourRoute

open Equiv Equiv.Perm Permutation PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn

variable {source : MapCode} {well : source.WellFormed}
variable {used : Set source.CanonicalEdgeDart} {ports : Set (Fin source.dartCount)}
variable {start finish : Fin source.dartCount}

abbrev p_primalContourCaps := source.rotationPermutation well
variable (route : CheckerboardContourRoute well (@p_primalContourCaps source well) used ports start finish)
variable (forest : NamedEdgeForest (source.checkerboardEdgeSource (@p_primalContourCaps source well))
  (source.checkerboardEdgeTarget (@p_primalContourCaps source well)) used)

/-- The middle point at the odd position is the actual original
midpoint of that kept crossing. -/
theorem primalTrackPath_midpoint (i : Fin route.count) :
    (route.primalTrackPath forest).vertex ⟨2*i.val+1,by have := i.isLt; omega⟩ =
      source.checkerboardMidpoint well (route.outgoing i.castSucc) :=
  NumberedOccurrencePath.ofSplitEdges_vertex_odd _ _ _ _ _ _ _ _ _ i

/-- No original edge midpoint from outside the kept edge set is a
vertex of the numbered primal path. -/
theorem primalTrackPath_avoids_midpoint (flag : Fin source.dartCount)
    (fresh : source.checkerboardEdgeName well flag ∉ used) (i : Fin (2*route.count+1)) :
    source.checkerboardMidpoint well flag ≠ (route.primalTrackPath forest).vertex i := by
  intro same
  by_cases even : i.val % 2 = 0
  · let j : Fin (route.count+1) := ⟨i.val/2,by have := i.isLt; omega⟩
    have index : i = ⟨2*j.val,by have := j.isLt; omega⟩ :=
      Fin.ext (by change i.val = 2*(i.val/2); omega)
    rw [index,route.primalTrackPath_vertex forest] at same
    exact Sum.inr_ne_inl same
  · let j : Fin route.count := ⟨i.val/2,by have := i.isLt; omega⟩
    have index : i = ⟨2*j.val+1,by have := j.isLt; omega⟩ :=
      Fin.ext (by change i.val = 2*(i.val/2)+1; omega)
    rw [index,route.primalTrackPath_midpoint forest] at same
    have name := Sum.inl.inj (Sum.inr.inj same)
    exact fresh (name.symm ▸ route.uses j)

variable (different : source.checkerboardEdgeName well start ≠ source.checkerboardEdgeName well finish)
variable (startFresh : source.checkerboardEdgeName well start ∉ used)
variable (finishFresh : source.checkerboardEdgeName well finish ∉ used)

/-- Extend the two ends by their literal active half-edges. -/
def primalCappedPath : NumberedOccurrencePath (source.checkerboardTrackGraph well) (2*route.count+2) :=
  (route.primalTrackPath forest).withEndDarts (source.checkerboardMidpoint well start)
    (source.checkerboardMidpoint well finish)
    (checkerboardTrackPrimalDart start) (checkerboardTrackVertexDart finish)
    (fun same => different (Sum.inl.inj (Sum.inr.inj same)))
    (route.primalTrackPath_avoids_midpoint forest start startFresh)
    (route.primalTrackPath_avoids_midpoint forest finish finishFresh)
    (by rw [route.primalTrackPath_start forest]; rfl)
    (by rw [route.primalTrackPath_finish forest]; rfl)

abbrev PrimalContourCaps.capped := route.primalCappedPath forest different startFresh finishFresh
open PrimalContourCaps

/-- The capped primal path ends at the checkerboard midpoint of the finish edge. -/
theorem primalCappedPath_finish :
    (capped route forest different startFresh finishFresh).vertex (Fin.last (2*route.count+2)) =
      source.checkerboardMidpoint well finish :=
  NumberedOccurrencePath.withEndDarts_finish _ _ _ _ _ _ _ _ _ _

/-- Every vertex of the capped primal path before the last is the start midpoint or a vertex of the
    primal track path. -/
theorem primalCappedPath_beforeLast (i : Fin (2*route.count+2)) :
    (capped route forest different startFresh finishFresh).vertex i.castSucc = source.checkerboardMidpoint well start ∨
      ∃ j : Fin (2*route.count+1),
        (capped route forest different startFresh finishFresh).vertex i.castSucc = (route.primalTrackPath forest).vertex j :=
  NumberedOccurrencePath.withEndDarts_beforeLast _ _ _ _ _ _ _ _ _ _ i

/-- A cap only adds the two named active primal tracks. Every other
track is one of the kept half-edges of a forest crossing. -/
theorem primalCappedPath_steps (i : Fin (2*route.count+2)) :
    let step := ((capped route forest different startFresh finishFresh).step i).1
    step = Sum.inl start ∨ step = Sum.inl finish ∨
      ∃ a, step = Sum.inl a ∧ source.checkerboardEdgeName well a ∈ used := by
  dsimp only
  apply NumberedOccurrencePath.withEndDarts_step_mem _ _ _ _ _ _ _ _ _ _
    {step | step = Sum.inl start ∨ step = Sum.inl finish ∨
      ∃ a, step = Sum.inl a ∧ source.checkerboardEdgeName well a ∈ used} ?_ ?_ ?_ i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · intro j
    exact Or.inr (Or.inr (route.primalTrackPath_used forest j))

end SymPlGH.Source.MapCode.CheckerboardContourRoute
