module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSearchRank
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackScheduleChild
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackReturn

/-!
# Rank descent for adaptive physical stack actions

The same literal stack operations used by the ordinary finite-type
search have a strict rank descent with the larger weighted-type cache
capacity. Numeric registration changes only the registry field. Cache
insertions and active-frame accounting determine the rank.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Reserving one insertion dominates at most `d` newly pending
children. The post-state reserve bound keeps subtraction exact. -/
theorem adaptivePhysicalSearchRank_lt_of_reserveIncrease
    {d n : ℕ}
    (before after : PhysicalTypeSearchState d)
    (hafter : adaptivePhysicalSearchReserve after ≤
      adaptivePhysicalSearchReserveLimit d n)
    (hreserve : adaptivePhysicalSearchReserve after =
      adaptivePhysicalSearchReserve before + 1)
    (hpending : physicalTypeStackPendingCount after.1.1 ≤
      physicalTypeStackPendingCount before.1.1 + d)
    (hstack : after.1.1.length ≤ before.1.1.length) :
    adaptivePhysicalSearchRank d n after <
      adaptivePhysicalSearchRank d n before := by
  have hgap :
      adaptivePhysicalSearchReserveLimit d n -
          adaptivePhysicalSearchReserve before =
        (adaptivePhysicalSearchReserveLimit d n -
          adaptivePhysicalSearchReserve after) + 1 := by
    omega
  unfold adaptivePhysicalSearchRank
  rw [hgap, Nat.mul_add]
  omega

/-- A fixed reserve and strictly less pending/depth work strictly
decrease the adaptive rank. -/
theorem adaptivePhysicalSearchRank_lt_of_pendingDepth
    {d n : ℕ}
    (before after : PhysicalTypeSearchState d)
    (hreserve : adaptivePhysicalSearchReserve after =
      adaptivePhysicalSearchReserve before)
    (hwork : 2 * physicalTypeStackPendingCount after.1.1 +
      after.1.1.length <
        2 * physicalTypeStackPendingCount before.1.1 +
          before.1.1.length) :
    adaptivePhysicalSearchRank d n after <
      adaptivePhysicalSearchRank d n before := by
  unfold adaptivePhysicalSearchRank
  rw [hreserve]
  omega

/-- Entering a fresh frame reserves its one future cache row. -/
theorem adaptivePhysicalSearchRank_enter_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (nextValues : List (Fin d))
    (hflag : frame.1 = false)
    (hnext : nextValues.length ≤ d)
    (hafter : adaptivePhysicalSearchReserve
      (((physicalTypeStackEnteredFrame frame nextValues :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) ≤
        adaptivePhysicalSearchReserveLimit d n) :
    adaptivePhysicalSearchRank d n
      (((physicalTypeStackEnteredFrame frame nextValues :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) <
      adaptivePhysicalSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply adaptivePhysicalSearchRank_lt_of_reserveIncrease
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    (((physicalTypeStackEnteredFrame frame nextValues :: rest,
      cache), lastRow) : PhysicalTypeSearchState d)
    hafter
  · simp [adaptivePhysicalSearchReserve,
      physicalTypeStackEnteredFrame, hflag]
    omega
  · simp only [physicalTypeStackPendingCount_cons]
    simp [physicalTypeStackEnteredFrame]
    omega
  · simp

/-- Scheduling a pending child consumes one pending value and
pushes one unentered frame, with unchanged reserve. -/
theorem adaptivePhysicalSearchRank_scheduleChild_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (value : Fin d)
    (remaining : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = value :: remaining) :
    adaptivePhysicalSearchRank d n
      (((freshPhysicalTypeChild frame.2.1 value ::
          (frame.1, (frame.2.1, (remaining, frame.2.2.2))) :: rest,
        cache), lastRow) : PhysicalTypeSearchState d) <
      adaptivePhysicalSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply adaptivePhysicalSearchRank_lt_of_pendingDepth
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    (((freshPhysicalTypeChild frame.2.1 value ::
        (frame.1, (frame.2.1, (remaining, frame.2.2.2))) :: rest,
      cache), lastRow) : PhysicalTypeSearchState d)
  · simp [adaptivePhysicalSearchReserve,
      freshPhysicalTypeChild, hflag]
  · simp [hpending, hflag, freshPhysicalTypeChild,
      physicalTypeStackPendingCount_cons]
    omega

/-- A complete cache hit removes an unentered call frame without
altering its cache or the registry. -/
theorem adaptivePhysicalSearchRank_hitReturn_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false) :
    adaptivePhysicalSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache), row) : PhysicalTypeSearchState d) <
      adaptivePhysicalSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  cases rest with
  | nil =>
      apply adaptivePhysicalSearchRank_lt_of_pendingDepth
        (((frame :: [], cache), lastRow) :
          PhysicalTypeSearchState d)
        ((((physicalTypeStackReturnProgram d).run ([], row),
          cache), row) : PhysicalTypeSearchState d)
      · simp [adaptivePhysicalSearchReserve, hflag]
      · simp [physicalTypeStackPendingCount_cons]
  | cons parent tail =>
      apply adaptivePhysicalSearchRank_lt_of_pendingDepth
        (((frame :: parent :: tail, cache), lastRow) :
          PhysicalTypeSearchState d)
        ((((physicalTypeStackReturnProgram d).run
            (parent :: tail, row), cache), row) :
          PhysicalTypeSearchState d)
      · simp [adaptivePhysicalSearchReserve, hflag,
          physicalTypeStackFrameWithReturned]
      · simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned]
        omega

/-- A terminal miss inserts one complete cache row while removing
an unentered frame. -/
theorem adaptivePhysicalSearchRank_terminalReturn_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false)
    (hcache : cache'.flatten.length =
      cache.flatten.length + 1)
    (hafter : adaptivePhysicalSearchReserve
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) ≤
        adaptivePhysicalSearchReserveLimit d n) :
    adaptivePhysicalSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) <
      adaptivePhysicalSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply adaptivePhysicalSearchRank_lt_of_reserveIncrease
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    ((((physicalTypeStackReturnProgram d).run (rest, row),
      cache'), row) : PhysicalTypeSearchState d)
    hafter
  · cases rest with
    | nil =>
        simp [adaptivePhysicalSearchReserve, hflag] at *
        omega
    | cons parent tail =>
        simp [adaptivePhysicalSearchReserve, hflag,
          physicalTypeStackFrameWithReturned] at *
        omega
  · cases rest with
    | nil => simp [physicalTypeStackPendingCount]
    | cons parent tail =>
        simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned]
        omega
  · cases rest <;> simp [physicalTypeStackReturnProgram_run]

/-- Finalization converts an entered frame into exactly one
completed cache row and pops that frame. -/
theorem adaptivePhysicalSearchRank_finalize_lt
    {d n : ℕ}
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hcache : cache'.flatten.length =
      cache.flatten.length + 1) :
    adaptivePhysicalSearchRank d n
      ((((physicalTypeStackReturnProgram d).run (rest, row),
        cache'), row) : PhysicalTypeSearchState d) <
      adaptivePhysicalSearchRank d n
        (((frame :: rest, cache), lastRow) :
          PhysicalTypeSearchState d) := by
  apply adaptivePhysicalSearchRank_lt_of_pendingDepth
    (((frame :: rest, cache), lastRow) :
      PhysicalTypeSearchState d)
    ((((physicalTypeStackReturnProgram d).run (rest, row),
      cache'), row) : PhysicalTypeSearchState d)
  · cases rest with
    | nil =>
        simp [adaptivePhysicalSearchReserve, hflag] at *
        omega
    | cons parent tail =>
        simp [adaptivePhysicalSearchReserve, hflag,
          physicalTypeStackFrameWithReturned] at *
        omega
  · cases rest with
    | nil => simp [physicalTypeStackPendingCount, hpending]
    | cons parent tail =>
        simp [physicalTypeStackPendingCount_cons,
          physicalTypeStackFrameWithReturned,
          hpending]

end SymPlGH.Problem.CaiChen
