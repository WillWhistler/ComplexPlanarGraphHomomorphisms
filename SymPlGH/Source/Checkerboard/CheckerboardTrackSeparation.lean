module

public import SymPlGH.Source.Checkerboard.CheckerboardActiveTracks

/-!
# Live charts and the retired tracks of a schedule prefix

The exact original-dart partition keeps the live edge names out of
both recorded forests. A retained edge keeps both original sides
and two distinct original half-edges.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}

/-- Distinct live darts retain distinct original addresses. -/
theorem CheckerboardForestRead.origin_injective
    (read : source.CheckerboardForestRead well state current valid origin)
    (length : state.1.1.length = current.dartCount)
    (partition : (state.1.1 ++ numericCheckerboardRecordedDarts state.2).Perm
      (List.range source.dartCount)) :
    Function.Injective origin := by
  have simple := (List.nodup_append'.mp (partition.nodup_iff.mpr List.nodup_range)).1
  intro a b same
  have aBound : a.val < state.1.1.length := length.symm ▸ a.isLt
  have bBound : b.val < state.1.1.length := length.symm ▸ b.isLt
  have address := congrArg Fin.val same
  rw [read.address a,read.address b,List.getElem?_eq_getElem aBound,List.getElem?_eq_getElem bBound] at address
  have equal : (⟨a.val,aBound⟩ : Fin state.1.1.length) = ⟨b.val,bBound⟩ :=
    simple.get_inj_iff.mp address
  exact Fin.ext (congrArg (fun i : Fin state.1.1.length => i.val) equal)

/-- Half-edges in the primal forest and edge-sides in the dual forest. -/
def checkerboardForestTracks (well : source.WellFormed) (history : List NumericCheckerboardEdit) :
    Set source.CheckerboardTrack :=
  {t | match t with
    | .inl d => source.checkerboardEdgeName well d ∈ source.checkerboardPrimalEdges history
    | .inr d => source.checkerboardEdgeName well d ∈ source.checkerboardDualEdges history}

/-- No retained original edge occurs in either recorded forest. -/
theorem CheckerboardForestRead.active_edges_disjoint
    (read : source.CheckerboardForestRead well state current valid origin)
    (mate : ∀ d, origin (current.pairing d) = source.pairing (origin d))
    (length : state.1.1.length = current.dartCount)
    (partition : (state.1.1 ++ numericCheckerboardRecordedDarts state.2).Perm
      (List.range source.dartCount))
    (recordNames : ∀ edit ∈ state.2, edit.2.1 ⊆ edit.1.2 ∧ edit.2.2 ⊆ edit.1.2) :
    Disjoint (checkerboardActiveOriginalEdges well origin)
      (source.checkerboardPrimalEdges state.2 ∪ source.checkerboardDualEdges state.2) := by
  have apart := (List.nodup_append'.mp (partition.nodup_iff.mpr List.nodup_range)).2.2
  have active (d : Fin current.dartCount) : (origin d).val ∈ state.1.1 := by
    have fit : d.val < state.1.1.length := length.symm ▸ d.isLt
    rw [read.address,List.getElem?_eq_getElem fit,Option.getD_some]
    exact List.getElem_mem fit
  apply Set.disjoint_left.mpr
  rintro _ ⟨d,rfl⟩ retired
  have liveName : (source.checkerboardEdgeName well (origin d)).val.val ∈ state.1.1 := by
    rw [checkerboardEdgeName_val,← mate d]
    rcases le_total (origin d).val (origin (current.pairing d)).val with earlier | later
    · rw [min_eq_left earlier]
      exact active d
    · rw [min_eq_right later]
      exact active (current.pairing d)
  apply apart liveName
  rw [numericCheckerboardRecordedDarts,List.mem_flatMap]
  rcases retired with first | second
  · obtain ⟨edit,written,named⟩ := List.mem_flatMap.mp first
    exact ⟨edit,written,(recordNames edit written).1 named⟩
  · obtain ⟨edit,written,named⟩ := List.mem_flatMap.mp second
    exact ⟨edit,written,(recordNames edit written).2 named⟩

/-- None of the three live chart spokes can also be a track of a
primal or dual tree. This includes any subsequent Steiner trimming. -/
theorem checkerboardChartTracks_disjoint_forest
    (colour : (current.componentPermutationSystem valid).CheckerboardColouring)
    (apart : Disjoint (checkerboardActiveOriginalEdges well origin)
      (source.checkerboardPrimalEdges state.2 ∪ source.checkerboardDualEdges state.2)) :
    Disjoint (checkerboardChartTracks origin colour) (source.checkerboardForestTracks well state.2) := by
  apply Set.disjoint_left.mpr
  intro arc live retired
  have active := checkerboardChartTracks_name well origin colour live
  apply (Set.disjoint_left.mp apart) active
  rcases arc with primal | dual
  · exact Or.inl retired
  · exact Or.inr retired

end SymPlGH.Source.MapCode
