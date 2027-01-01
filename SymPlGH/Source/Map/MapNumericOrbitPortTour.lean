module

public import SymPlGH.Source.Numeric.NumericOrbitTourToList
public import SymPlGH.Source.Map.MapOrbitPortList
public import SymPlGH.Source.Map.MapPermutations

/-!
# Numeric orbit tours include singleton vertices

The source-paid table tour enumerates a moved permutation cycle in
rotation order. A fixed point contributes its one physical port.
Together these cases match `orbitPortList` on every dart.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian

private theorem iterate_fixed_replicate
    {A : Type} (step : A → A) (start : A)
    (hfixed : step start = start) (count : ℕ) :
    List.iterate step start count = List.replicate count start := by
  induction count with
  | zero => rfl
  | succ count ih =>
      simp [List.iterate, hfixed, ih, List.replicate_succ]

/-- The numeric orbit tour of a permutation is its orbit port list. -/
theorem numericOrbitTour_permutation_orbitPortList
    {count : ℕ} (step : Equiv.Perm (Fin count))
    (start : Fin count) :
    numericOrbitTour (numericSuccessorTable step) start.val =
      (MapCode.orbitPortList step start).map Fin.val := by
  by_cases hfixed : step start = start
  · have hcount : 0 < count := by omega
    have hreplicate := iterate_fixed_replicate
      (step : Fin count → Fin count) start hfixed count
    have hprefix :
        numericFirstOccurrences
          (List.replicate count start.val) = [start.val] := by
      have hcount' : count = (count - 1) + 1 := by omega
      have hrep : List.replicate count start.val =
          start.val :: List.replicate (count - 1) start.val := by
        calc
          List.replicate count start.val =
              List.replicate ((count - 1) + 1) start.val :=
            congrArg (fun n => List.replicate n start.val) hcount'
          _ = _ := by simp [List.replicate_succ]
      rw [hrep]
      change numericFirstOccurrences
        ([start.val] ++ List.replicate (count - 1) start.val) =
          [start.val]
      exact numericFirstOccurrences_append_eq_prefix
        [start.val] (List.replicate (count - 1) start.val)
        (by simp) (by simp)
    rw [numericOrbitTour, numericOrbitTourVisits_permutation,
      hreplicate, List.map_replicate, hprefix]
    simp [MapCode.orbitPortList, hfixed]
  · have hmoved : start ∈ step.supportFinset :=
      Equiv.Perm.mem_supportFinset_iff.mpr hfixed
    simpa [MapCode.orbitPortList, hfixed] using
      (numericOrbitTourProgram_permutation_toList
        step start hmoved)

/-- The numeric orbit tour of the rotation of a map is its rotation orbit list. -/
theorem numericOrbitTour_rotation_orbitPortList
    (code : MapCode) (hwell : code.WellFormed)
    (start : Fin code.dartCount) :
    numericOrbitTour (numericSuccessorTable code.rotation)
        start.val =
      (MapCode.orbitPortList (code.rotationPermutation hwell)
        start).map Fin.val := by
  have htable : numericSuccessorTable code.rotation =
      numericSuccessorTable (code.rotationPermutation hwell) := by
    congr 1
  rw [htable]
  exact numericOrbitTour_permutation_orbitPortList
    (code.rotationPermutation hwell) start

end SymPlGH.Source
