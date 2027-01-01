module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalSearchMarkers

/-!
# Certified physical actions for adaptive type search

The controller's five literal stack actions are counted here without
a recursive call tree. Entry, terminal return, and return without
insertion each process one call. Terminal return and finalization insert one completed
cache row. The rank gives a uniform bound on all actions; exactness of
the final partial cache separately bounds insertions. A concrete
weighted controller can certify each transition against this relation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- One literal physical stack transition. The last two indices
record calls processed and completed cache insertions. -/
inductive AdaptivePhysicalAction (d n : ℕ) :
    PhysicalTypeSearchState d →
    PhysicalTypeSearchState d → ℕ → ℕ → Prop
  | enter
      (frame : PhysicalTypeStackFrame d)
      (rest : List (PhysicalTypeStackFrame d))
      (cache : List (List (List (Fin d))))
      (lastRow nextValues : List (Fin d))
      (hflag : frame.1 = false)
      (hnext : nextValues.length ≤ d)
      (hafter : adaptivePhysicalSearchReserve
        (((physicalTypeStackEnteredFrame frame nextValues :: rest,
          cache), lastRow) : PhysicalTypeSearchState d) ≤
          adaptivePhysicalSearchReserveLimit d n) :
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        ((physicalTypeStackEnteredFrame frame nextValues :: rest,
          cache), lastRow) 1 0
  | schedule
      (frame : PhysicalTypeStackFrame d)
      (rest : List (PhysicalTypeStackFrame d))
      (cache : List (List (List (Fin d))))
      (lastRow : List (Fin d))
      (value : Fin d)
      (remaining : List (Fin d))
      (hflag : frame.1 = true)
      (hpending : frame.2.2.1 = value :: remaining) :
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        ((freshPhysicalTypeChild frame.2.1 value ::
            (frame.1, (frame.2.1,
              (remaining, frame.2.2.2))) :: rest,
          cache), lastRow) 0 0
  | returnWithoutInsert
      (frame : PhysicalTypeStackFrame d)
      (rest : List (PhysicalTypeStackFrame d))
      (cache : List (List (List (Fin d))))
      (lastRow row : List (Fin d))
      (hflag : frame.1 = false) :
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        (((physicalTypeStackReturnProgram d).run
            (rest, row), cache), row) 1 0
  | terminal
      (frame : PhysicalTypeStackFrame d)
      (rest : List (PhysicalTypeStackFrame d))
      (cache cache' : List (List (List (Fin d))))
      (lastRow row : List (Fin d))
      (hflag : frame.1 = false)
      (hcache : cache'.flatten.length =
        cache.flatten.length + 1)
      (hafter : adaptivePhysicalSearchReserve
        ((((physicalTypeStackReturnProgram d).run
            (rest, row), cache'), row) :
              PhysicalTypeSearchState d) ≤
          adaptivePhysicalSearchReserveLimit d n) :
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        (((physicalTypeStackReturnProgram d).run
            (rest, row), cache'), row) 1 1
  | finalize
      (frame : PhysicalTypeStackFrame d)
      (rest : List (PhysicalTypeStackFrame d))
      (cache cache' : List (List (List (Fin d))))
      (lastRow row : List (Fin d))
      (hflag : frame.1 = true)
      (hpending : frame.2.2.1 = [])
      (hcache : cache'.flatten.length =
        cache.flatten.length + 1) :
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        (((physicalTypeStackReturnProgram d).run
            (rest, row), cache'), row) 0 1

/-- Every certified literal action lowers the adaptive rank. -/
theorem AdaptivePhysicalAction.rank_lt
    {d n : ℕ}
    {before after : PhysicalTypeSearchState d}
    {calls misses : ℕ}
    (action : AdaptivePhysicalAction d n
      before after calls misses) :
    adaptivePhysicalSearchRank d n after <
      adaptivePhysicalSearchRank d n before := by
  cases action with
  | enter frame rest cache lastRow nextValues hflag hnext hafter =>
      exact adaptivePhysicalSearchRank_enter_lt
        frame rest cache lastRow nextValues
        hflag hnext hafter
  | schedule frame rest cache lastRow value remaining hflag hpending =>
      exact adaptivePhysicalSearchRank_scheduleChild_lt
        frame rest cache lastRow value remaining
        hflag hpending
  | returnWithoutInsert frame rest cache lastRow row hflag =>
      exact adaptivePhysicalSearchRank_hitReturn_lt
        frame rest cache lastRow row hflag
  | terminal frame rest cache cache' lastRow row hflag hcache hafter =>
      exact adaptivePhysicalSearchRank_terminalReturn_lt
        frame rest cache cache' lastRow row
        hflag hcache hafter
  | finalize frame rest cache cache' lastRow row hflag hpending hcache =>
      exact adaptivePhysicalSearchRank_finalize_lt
        frame rest cache cache' lastRow row
        hflag hpending hcache

/-- Cache size changes by exactly the insertion count recorded on
the action. -/
theorem AdaptivePhysicalAction.cache_count
    {d n : ℕ}
    {before after : PhysicalTypeSearchState d}
    {calls misses : ℕ}
    (action : AdaptivePhysicalAction d n
      before after calls misses) :
    after.1.2.flatten.length =
      before.1.2.flatten.length + misses := by
  cases action with
  | enter => rfl
  | schedule => rfl
  | returnWithoutInsert => rfl
  | terminal frame rest cache cache' lastRow row hflag hcache hafter =>
      simpa using hcache
  | finalize frame rest cache cache' lastRow row hflag hpending hcache =>
      simpa using hcache

/-- A finite sequence of literal physical actions, carrying exact
states and exact counts through consecutive transitions. -/
inductive AdaptivePhysicalActionTrace (d n : ℕ) :
    PhysicalTypeSearchState d →
    PhysicalTypeSearchState d →
    ℕ → ℕ → ℕ → Prop
  | refl (state : PhysicalTypeSearchState d) :
      AdaptivePhysicalActionTrace d n state state 0 0 0
  | cons {first middle last : PhysicalTypeSearchState d}
      {steps calls misses actionCalls actionMisses : ℕ}
      (action : AdaptivePhysicalAction d n
        first middle actionCalls actionMisses)
      (tail : AdaptivePhysicalActionTrace d n
        middle last steps calls misses) :
      AdaptivePhysicalActionTrace d n first last
        (steps + 1) (actionCalls + calls)
        (actionMisses + misses)

/-- The miss counter exactly equals the increase in completed
cache rows across a certified action sequence. -/
theorem AdaptivePhysicalActionTrace.cache_count
    {d n : ℕ}
    {first last : PhysicalTypeSearchState d}
    {steps calls misses : ℕ}
    (trace : AdaptivePhysicalActionTrace d n
      first last steps calls misses) :
    last.1.2.flatten.length =
      first.1.2.flatten.length + misses := by
  induction trace with
  | refl state => simp
  | cons action tail ih =>
      have hcache := action.cache_count
      omega

end SymPlGH.Problem.CaiChen
