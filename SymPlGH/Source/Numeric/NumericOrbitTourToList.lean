module

public import SymPlGH.Source.Numeric.NumericOrbitTourCorrectness
public import SymPlGH.Source.Numeric.NumericFirstOccurrencesPrefix
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Numeric tour equals the mathematical permutation cycle

For a moved starting dart, the proof-side `Perm.toList` is the nodup
initial segment of the table-length visit row. Every later visit
belongs to the same cycle, so first-occurrence dedup returns exactly
that list in forward order. Fixed points are excluded because Mathlib
defines their `toList` to be empty, while the physical fold visits
the starting table cell once.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian

/-- First-occurrence dedup of a full-size finite permutation walk is
exactly its nontrivial forward cycle. -/
theorem numericFirstOccurrences_iterate_eq_toList
    {count : ℕ} (step : Equiv.Perm (Fin count))
    (start : Fin count)
    (hmoved : start ∈ step.supportFinset) :
    numericFirstOccurrences
        ((List.iterate step start count).map Fin.val) =
      (step.toList start).map Fin.val := by
  let cycleLength := (step.cycleOf start).supportFinset.card
  have hcount : cycleLength ≤ count := by
    calc
      cycleLength ≤ Fintype.card (Fin count) :=
        Finset.card_le_univ _
      _ = count := Fintype.card_fin count
  let tail := List.iterate step
    ((step : Fin count → Fin count)^[cycleLength] start)
    (count - cycleLength)
  have hdecomp : List.iterate step start count =
      step.toList start ++ tail := by
    change List.iterate step start count =
      List.iterate step start cycleLength ++ tail
    calc
      List.iterate step start count =
          List.iterate step start
            (cycleLength + (count - cycleLength)) :=
        congrArg (List.iterate step start) (by omega)
      _ = List.iterate step start cycleLength ++ tail :=
        List.iterate_add step start cycleLength
          (count - cycleLength)
  have hcovered : ∀ value ∈ tail,
      value ∈ step.toList start := by
    intro value hmem
    have hwhole : value ∈ List.iterate step start count := by
      rw [hdecomp]
      exact List.mem_append_right _ hmem
    obtain ⟨power, _, rfl⟩ := List.mem_iterate.mp hwhole
    have hpower :
        ((step : Fin count → Fin count)^[power]) start =
          (step ^ power) start := by
      exact congrFun (Equiv.Perm.iterate_eq_pow step power) start
    rw [hpower]
    exact (Equiv.Perm.pow_apply_mem_toList_iff_mem_supportFinset).mpr
      hmoved
  have hnodup : ((step.toList start).map Fin.val).Nodup :=
    (Equiv.Perm.nodup_toList step start).map Fin.val_injective
  rw [hdecomp, List.map_append]
  exact numericFirstOccurrences_append_eq_prefix
    ((step.toList start).map Fin.val) (tail.map Fin.val)
    hnodup
    (by
      intro value hmem
      obtain ⟨dart, hdart, rfl⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨dart, hcovered dart hdart, rfl⟩)

/-- The actual source-paid standard-TM2 tour prints exactly the
mathematical face-tour word on a complete permutation table at every
moved starting dart. -/
theorem numericOrbitTourProgram_permutation_toList
    {count : ℕ} (step : Equiv.Perm (Fin count))
    (start : Fin count)
    (hmoved : start ∈ step.supportFinset) :
    numericOrbitTourProgram.run
        (numericSuccessorTable step, start.val) =
      (step.toList start).map Fin.val := by
  rw [numericOrbitTourProgram_run]
  unfold numericOrbitTour
  rw [numericOrbitTourVisits_permutation step start]
  exact numericFirstOccurrences_iterate_eq_toList
    step start hmoved

end SymPlGH.Source
