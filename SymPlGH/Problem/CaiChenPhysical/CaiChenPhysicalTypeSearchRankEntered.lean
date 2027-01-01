module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankActions
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeEnteredStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheUpdate

/-!
# Rank descent for the entered physical type-search branch

The actual source-paid entered controller either consumes one
pending child value and pushes an unentered child, or finalizes its
completed frame into one cache row. Both actions strictly lower the
rank. The cache-level bound is the exact input condition required by
the physical insert machine; the complete search invariant supplies
it at valid states.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Every entered branch action of the literal controller lowers
the polynomial rank, given the cache index bound that makes the
insertion succeed. -/
theorem physicalTypeEnteredStepProgram_rank_lt
    {d n : ℕ}
    (default : Fin d)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = true)
    (hindex : frame.2.1.length < cache.length) :
    physicalTypeSearchRank d n
      ((physicalTypeEnteredStepProgram d default).run
        ((frame :: rest, cache), lastRow)) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  cases hpending : frame.2.2.1 with
  | nil =>
      rw [physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache lastRow]
      rw [physicalTypeStackFinalizeProgram_run]
      dsimp only
      exact physicalTypeSearchRank_finalize_lt
        frame rest cache
        ((insertPhysicalTypeProgram d).run
          ((frame.2.1.length,
            (typeUnionProgram d).run frame.2.2.2),
            cache))
        lastRow ((typeUnionProgram d).run frame.2.2.2)
        hflag hpending
        (insertPhysicalTypeProgram_total_rows_succ
          d frame.2.1.length
          ((typeUnionProgram d).run frame.2.2.2)
          cache hindex)
  | cons value remaining =>
      rw [physicalTypeEnteredStepProgram_run_pending
        d default frame rest value remaining
        hpending cache lastRow]
      rw [physicalTypeStackScheduleChildProgram_run]
      simp only [hpending]
      exact physicalTypeSearchRank_scheduleChild_lt
        frame rest cache lastRow value remaining
          hflag hpending

end SymPlGH.Problem.CaiChen
