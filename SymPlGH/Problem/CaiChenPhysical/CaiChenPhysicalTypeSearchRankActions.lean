module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankCounters
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackScheduleChild
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackReturn

/-!
# Rank changes of literal type-search stack actions

These arithmetic lemmas connect the controller's physical frame
updates to the polynomial termination rank. A new entered frame
reserves one future cache insertion; scheduling a child spends one
pending value and temporarily grows the stack by one. Returned rows
do not change either the pending or entered count.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Entering an unentered frame strictly decreases the physical
search rank when its scanner has at most one value per domain state.
The post-state reserve bound is supplied by the maintained valid-state
invariant. -/
theorem physicalTypeSearchRank_enter_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (nextValues : List (Fin d))
    (hflag : frame.1 = false)
    (hnext : nextValues.length ≤ d)
    (hafter : physicalTypeSearchReserve
      (((physicalTypeStackEnteredFrame frame nextValues :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) ≤
        physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      (((physicalTypeStackEnteredFrame frame nextValues :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply physicalTypeSearchRank_lt_of_reserveIncrease
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    (((physicalTypeStackEnteredFrame frame nextValues :: rest,
      cache), lastRow) : PhysicalTypeSearchState d)
    hafter
  · simp [physicalTypeSearchReserve,
      physicalTypeStackEnteredFrame, hflag]
    omega
  · simp only [physicalTypeStackPendingCount_cons]
    simp [physicalTypeStackEnteredFrame]
    omega
  · simp

/-- Scheduling a pending child leaves the reserve fixed. One pending
value is consumed and one fresh unentered frame is pushed; the
weighted pending/depth part of the rank falls by one. -/
theorem physicalTypeSearchRank_scheduleChild_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (value : Fin d)
    (remaining : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = value :: remaining) :
    physicalTypeSearchRank d n
      (((freshPhysicalTypeChild frame.2.1 value ::
          (frame.1, (frame.2.1, (remaining, frame.2.2.2))) :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply physicalTypeSearchRank_lt_of_pendingDepth
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    (((freshPhysicalTypeChild frame.2.1 value ::
        (frame.1, (frame.2.1, (remaining, frame.2.2.2))) :: rest,
      cache), lastRow) : PhysicalTypeSearchState d)
  · simp [physicalTypeSearchReserve,
      freshPhysicalTypeChild, hflag]
  · simp [hpending, hflag, freshPhysicalTypeChild,
      physicalTypeStackPendingCount_cons]
    omega

/-- A cache hit removes its unentered call frame. Returning the row
to a parent only changes that parent's returned-row list, so the
reserve and pending count stay fixed while stack depth falls. -/
theorem physicalTypeSearchRank_hitReturn_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false) :
    physicalTypeSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache), row) : PhysicalTypeSearchState d) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  cases rest with
  | nil =>
      apply physicalTypeSearchRank_lt_of_pendingDepth
        (((frame :: [], cache), lastRow) :
          PhysicalTypeSearchState d)
        ((((physicalTypeStackReturnProgram d).run ([], row),
          cache), row) : PhysicalTypeSearchState d)
      · simp [physicalTypeSearchReserve, hflag]
      · simp [physicalTypeStackPendingCount_cons]
  | cons parent tail =>
      apply physicalTypeSearchRank_lt_of_pendingDepth
        (((frame :: parent :: tail, cache), lastRow) :
          PhysicalTypeSearchState d)
        ((((physicalTypeStackReturnProgram d).run
            (parent :: tail, row), cache), row) :
          PhysicalTypeSearchState d)
      · simp [physicalTypeSearchReserve, hflag,
          physicalTypeStackFrameWithReturned]
      · simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned]
        omega

/-- A terminal miss inserts one cache row while removing an
unentered frame. The reserve grows by one and the pending/depth
work does not grow. -/
theorem physicalTypeSearchRank_terminalReturn_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false)
    (hcache : cache'.flatten.length =
      cache.flatten.length + 1)
    (hafter : physicalTypeSearchReserve
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) ≤
        physicalTypeSearchReserveLimit d n) :
    physicalTypeSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply physicalTypeSearchRank_lt_of_reserveIncrease
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    ((((physicalTypeStackReturnProgram d).run (rest, row),
      cache'), row) : PhysicalTypeSearchState d)
    hafter
  · cases rest with
    | nil =>
        simp [physicalTypeSearchReserve, hflag] at *
        omega
    | cons parent tail =>
        simp [physicalTypeSearchReserve, hflag,
          physicalTypeStackFrameWithReturned] at *
        omega
  · cases rest with
    | nil => simp [physicalTypeStackPendingCount]
    | cons parent tail =>
        simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned]
        omega
  · cases rest <;> simp [physicalTypeStackReturnProgram_run]

/-- Finalization converts one entered frame to one cache row.
The reserve is unchanged and stack depth falls by one. -/
theorem physicalTypeSearchRank_finalize_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hcache : cache'.flatten.length =
      cache.flatten.length + 1) :
    physicalTypeSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) <
      physicalTypeSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply physicalTypeSearchRank_lt_of_pendingDepth
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    ((((physicalTypeStackReturnProgram d).run (rest, row),
      cache'), row) : PhysicalTypeSearchState d)
  · cases rest with
    | nil =>
        simp [physicalTypeSearchReserve, hflag] at *
        omega
    | cons parent tail =>
        simp [physicalTypeSearchReserve, hflag,
          physicalTypeStackFrameWithReturned] at *
        omega
  · cases rest with
    | nil => simp [physicalTypeStackPendingCount, hpending]
    | cons parent tail =>
        simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned,
          hpending]

end SymPlGH.Problem.CaiChen
