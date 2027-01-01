module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentDriverFrameSound

/-!
# Initial swapped frame rows persist through group processing

The physical controller only appends batch witnesses. Thus all
source-frame rows, after the adjacent numeric swap, remain in the
final output. This is the input needed for common-prefix coverage at
unaffected coordinates.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- One group step leaves every accumulated row in place. -/
theorem adjacentDriverStep_retains_row
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ accumulated) :
    row ∈
      ((adjacentGroupDriverStepProgram d default
        operation binary).run
          ((source, left),
            (remaining, accumulated))).2.2 := by
  rw [adjacentGroupDriverStepProgram_run]
  cases hselected : remaining.head?.bind
      (fun root => (adjacentAnchorAtValueProgram d).run
        ((adjacentOldCoordinate binary left,
          root), source.2)) with
  | none => simpa only [hselected] using hrow
  | some anchor =>
      simp only [hselected]
      exact List.mem_append.mpr (Or.inl hrow)

/-- Every row in the initially accumulated list survives a fixed
number of physical group rounds. -/
theorem adjacentDriverRounds_retains_row
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool) (fuel : ℕ)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (remaining : List (Fin d))
    (accumulated : List (List (Fin d)))
    (row : List (Fin d))
    (hrow : row ∈ accumulated) :
    row ∈
      ((adjacentGroupDriverRoundsProgram d default
        operation binary fuel).run
          ((source, left),
            (remaining, accumulated))).2.2 := by
  induction fuel generalizing remaining accumulated with
  | zero => exact hrow
  | succ fuel ih =>
      rw [adjacentGroupDriverRoundsProgram_run_succ]
      let next :=
        (adjacentGroupDriverStepProgram d default
          operation binary).run
            ((source, left),
              (remaining, accumulated))
      have hcontext : next.1 = (source, left) :=
        adjacentGroupDriverStep_context d default
          operation binary source left remaining
            accumulated
      have hretained : row ∈ next.2.2 :=
        adjacentDriverStep_retains_row d default
          operation binary source left remaining
            accumulated row hrow
      have hnextEq : next = ((source, left), next.2) := by
        have heta : next = (next.1, next.2) := by
          cases next
          rfl
        rw [hcontext] at heta
        exact heta
      change row ∈
        ((adjacentGroupDriverRoundsProgram d default
          operation binary fuel).run next).2.2
      rw [hnextEq]
      exact ih next.2.1 next.2.2 hretained

/-- The actual observed-value program keeps the complete initial
physical swap of every source row. -/
theorem adjacentGroupDriverObservedProgram_retains_initial
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (source : List Unit × List (List (Fin d)))
    (left : ℕ)
    (row : List (Fin d))
    (hrow : row ∈
      (adjacentSwapRowsProgram d default).run
        (source.2, (left, left + 1))) :
    row ∈
      ((adjacentGroupDriverObservedProgram d default
        operation binary).run (source, left)).2.2 := by
  rw [adjacentGroupDriverObservedProgram_run]
  exact adjacentDriverRounds_retains_row
    d default operation binary d source left
    ((frameNextValuesProgram d).run
      (adjacentOldCoordinate binary left, source.2))
    ((adjacentSwapRowsProgram d default).run
      (source.2, (left, left + 1))) row hrow

/-- A source-frame tuple survives as its exact swapped tuple in the
physical output. No semantic witness is chosen by the program. -/
theorem adjacentGroupDriverObservedProgram_retains_source
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (binary : Bool)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (left right : Fin n)
    (hnext : right.val = left.val + 1)
    (tuple : Fin n → Fin d)
    (hrow : List.ofFn tuple ∈ rows) :
    List.ofFn (swapTuple left right tuple) ∈
      ((adjacentGroupDriverObservedProgram d default
        operation binary).run
          ((markers, rows), left.val)).2.2 := by
  apply adjacentGroupDriverObservedProgram_retains_initial
    d default operation binary (markers, rows)
      left.val
  rw [adjacentSwapRowsProgram_run]
  apply List.mem_map.mpr
  refine ⟨List.ofFn tuple, hrow, ?_⟩
  simpa [hnext, swapTuple, Function.comp_def]
    using (numericSwapList_ofFn default tuple
      left right)

end SymPlGH.Problem.CaiChen
