module

public import SymPlGH.Source.Numeric.NumericOrbitTourProgram
public import SymPlGH.Algorithm.Pfaffian.NumericOrbitScanBridge
public import Mathlib.Data.List.Iterate

/-!
# Exact visits of a finite permutation tour

On a complete successor table, the source-paid tour fold visits the
first `fuel` iterates of the supplied permutation in their forward
order. This semantic bridge precedes identification of the deduplicated
list with Mathlib's permutation `toList` cycle representation.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The literal physical fold records exactly the finite permutation
iterates, while retaining an arbitrary initial visited prefix. -/
theorem numericOrbitTour_stateAfter_permutation
    {count : ℕ} (step : Fin count → Fin count)
    (current : Fin count) (visited : List ℕ) (fuel : ℕ) :
    stateAfter numericOrbitTourStep
      (numericSuccessorTable step, (current.val, visited))
      (List.replicate fuel ()) =
    (numericSuccessorTable step,
      ((step^[fuel] current).val,
        visited ++ (List.iterate step current fuel).map Fin.val)) := by
  induction fuel generalizing current visited with
  | zero =>
      simp [stateAfter]
  | succ fuel ih =>
      simp only [List.replicate_succ, stateAfter,
        List.foldl_cons, numericOrbitTourStep,
        numericSuccessorTable_getD]
      change stateAfter numericOrbitTourStep
        (numericSuccessorTable step,
          ((step current).val, visited ++ [current.val]))
        (List.replicate fuel ()) = _
      rw [ih (step current) (visited ++ [current.val])]
      simp [List.iterate, List.map_cons,
        List.append_assoc, Function.iterate_succ]

/-- The actual table-length visited row is the complete numeric
prefix of the permutation orbit. -/
theorem numericOrbitTourVisits_permutation
    {count : ℕ} (step : Fin count → Fin count)
    (start : Fin count) :
    numericOrbitTourVisits (numericSuccessorTable step) start.val =
      (List.iterate step start count).map Fin.val := by
  simp [numericOrbitTourVisits,
    numericOrbitTour_stateAfter_permutation,
    numericSuccessorTable_length]

end SymPlGH.Source
