module

public import SymPlGH.Problem.Entrance.EntranceSquarePaidPrefix

/-!
# Read every untouched original owner in the emitted square prefix
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

variable {l r : ℕ} {P : Presentation l r}

/-- If the original number belongs to no selected square,
the original row is read at the same index. -/
theorem entrancePaidSquarePrefixProgram_atOrdinary (fallback : PaidEntranceTemplate P)
    (old : List (EntrancePaidOwnerRow P)) (squares : List (EntrancePaidSquareRow P))
    (i : ℕ) (within : i < old.length) (untouched : i ∉ squares.map Prod.fst) :
    ((entrancePaidSquarePrefixProgram P fallback).run (old,squares))[i]? = old[i]? := by
  have past : (squares.map Prod.fst).idxOf i = squares.length := by
    rw [List.idxOf_of_notMem untouched,List.length_map]
  rw [entrancePaidSquarePrefixProgram_run,List.getElem?_append_left (by
    simpa only [List.length_mapIdx] using within),List.getElem?_eq_getElem (by
      simpa only [List.length_mapIdx] using within),List.getElem_mapIdx]
  simp only [past,List.getElem?_length,Option.map_none,Option.getD_none,List.getElem?_eq_getElem within]

end SymPlGH.TwoSorted.NativeSourceOneRoster
