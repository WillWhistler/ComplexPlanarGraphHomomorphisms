module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFreshQuery
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackDescending
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalTerminalStep

/-!
# Weighted freshness across a physical type-search stack

Each entered frame carries the selected supported weighted-ray name
whose exact type was absent from the cache when the frame was
entered. Registry extension preserves names. Inserting a completed
child type at the top frame's level leaves every lower entered
frame fresh because their prefix lengths are strictly smaller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every entered frame retains a real weighted-ray witness missing
from its cache level. Unentered frames are unconstrained. -/
def AreEnteredAdaptiveFramesFresh
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  ∀ frame ∈ stack, frame.1 = true →
    IsFreshAdaptiveFrame P f registry cache frame

/-- All entered-frame witnesses survive append-only discovery of
weighted rays. -/
theorem AreEnteredAdaptiveFramesFresh.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      old cache stack) :
    AreEnteredAdaptiveFramesFresh P f newer
      cache stack := by
  intro frame hframe hentered
  exact (hfresh frame hframe hentered).of_registry_prefix
    P f old newer hprefix cache frame

/-- A completed type inserted at a deeper top level leaves every
lower entered frame's cache level and witness unchanged. -/
theorem AreEnteredAdaptiveFramesFresh.of_insert_top_level
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache (top :: rest))
    (hdescending : ArePhysicalStackPrefixesDescending
      (top :: rest))
    (row : List (Fin d)) :
    AreEnteredAdaptiveFramesFresh P f registry
      ((insertPhysicalTypeProgram d).run
        ((top.2.1.length, row), cache)) rest := by
  intro frame hframe hentered
  have hshort : frame.2.1.length <
      top.2.1.length :=
    hdescending.1 frame hframe
  exact (hfresh frame (by simp [hframe])
    hentered).of_insert_other_level P f registry
      cache frame top.2.1.length
      (Ne.symm (Nat.ne_of_lt hshort)) row

/-- Entering the current missed frame adds its query witness while
the unchanged lower frames retain theirs. -/
theorem AreEnteredAdaptiveFramesFresh.of_enter
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache (frame :: rest))
    (htopFresh : IsFreshAdaptiveFrame P f
      registry cache frame)
    (nextValues : List (Fin d)) :
    AreEnteredAdaptiveFramesFresh P f registry cache
      ((physicalTypeStackEnterProgram d).run
        (frame :: rest, nextValues)) := by
  rw [physicalTypeStackEnterProgram_run]
  intro current hcurrent hentered
  rcases List.mem_cons.mp hcurrent with
    htop | hlower
  · subst current
    exact htopFresh.of_entered P f registry
      cache frame nextValues
  · exact hfresh current (by simp [hlower])
      hentered

/-- Appending an exact returned child row to the parent changes
neither its prefix nor its entered flag, and changes no cache. -/
theorem AreEnteredAdaptiveFramesFresh.of_return
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (stack : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache stack)
    (row : List (Fin d)) :
    AreEnteredAdaptiveFramesFresh P f registry cache
      ((physicalTypeStackReturnProgram d).run
        (stack, row)) := by
  cases stack with
  | nil =>
      simp [physicalTypeStackReturnProgram_run,
        AreEnteredAdaptiveFramesFresh]
  | cons parent rest =>
      rw [physicalTypeStackReturnProgram_run]
      intro current hcurrent hentered
      rcases List.mem_cons.mp hcurrent with
        hparent | hlower
      · subst current
        have hparentFresh : IsFreshAdaptiveFrame
            P f registry cache parent :=
          hfresh parent (by simp)
            (by simpa [physicalTypeStackFrameWithReturned]
              using hentered)
        simpa [IsFreshAdaptiveFrame,
          physicalTypeStackFrameWithReturned]
          using hparentFresh
      · exact hfresh current (by simp [hlower])
          hentered

/-- Scheduling a child pushes an unentered frame and retains the
fresh weighted witnesses of every existing entered frame. -/
theorem AreEnteredAdaptiveFramesFresh.of_schedule_child
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (default : Fin d)
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache (top :: rest)) :
    AreEnteredAdaptiveFramesFresh P f registry cache
      ((physicalTypeStackScheduleChildProgram
        d default).run (top :: rest)).2 := by
  cases hpending : top.2.2.1 with
  | nil =>
      simpa [physicalTypeStackScheduleChildProgram_run,
        hpending] using hfresh
  | cons value remaining =>
      rw [physicalTypeStackScheduleChildProgram_run]
      simp only [hpending]
      intro current hcurrent hentered
      rcases List.mem_cons.mp hcurrent with
        hchild | htail
      · subst current
        simp [freshPhysicalTypeChild] at hentered
      · rcases List.mem_cons.mp htail with
          hparent | hlower
        · subst current
          exact hfresh top (by simp) hentered
        · exact hfresh current
            (by simp [hlower]) hentered

/-- Finalizing the current top frame inserts at its level, pops it,
and returns its union row. Strict prefix descent ensures the cache
insertion cannot invalidate any entered ancestor witness. -/
theorem AreEnteredAdaptiveFramesFresh.of_finalize
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache (top :: rest))
    (hdescending : ArePhysicalStackPrefixesDescending
      (top :: rest)) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (top :: rest, cache)
    AreEnteredAdaptiveFramesFresh P f registry
      result.2.2 result.2.1 := by
  let row := (typeUnionProgram d).run top.2.2.2
  have htail : AreEnteredAdaptiveFramesFresh P f
      registry
        ((insertPhysicalTypeProgram d).run
          ((top.2.1.length, row), cache)) rest :=
    hfresh.of_insert_top_level P f registry
      cache top rest hdescending row
  rw [physicalTypeStackFinalizeProgram_run]
  exact htail.of_return P f registry
    ((insertPhysicalTypeProgram d).run
      ((top.2.1.length, row), cache)) rest row

/-- Both entered-frame physical actions preserve all live weighted
miss witnesses. The pending branch schedules one unentered child;
the exhausted branch inserts at the current top level and returns. -/
theorem publicAdaptivePhysicalEnteredStepProgram_preserves_fresh
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (default : Fin d)
    (cache : List (List (List (Fin d))))
    (top : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (lastRow : List (Fin d))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      registry cache (top :: rest))
    (hdescending : ArePhysicalStackPrefixesDescending
      (top :: rest)) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((top :: rest, cache), lastRow))
    AreEnteredAdaptiveFramesFresh P f registry
      result.2.1.2 result.2.1.1 := by
  rw [publicAdaptivePhysicalEnteredStepProgram_run]
  cases hpending : top.2.2.1 with
  | nil =>
      rw [physicalTypeEnteredStepProgram_run_final
        d default top rest hpending cache lastRow]
      exact hfresh.of_finalize P f registry
        cache top rest hdescending
  | cons value remaining =>
      rw [physicalTypeEnteredStepProgram_run_pending
        d default top rest value remaining
          hpending cache lastRow]
      exact hfresh.of_schedule_child P f registry
        cache default top rest

/-- A terminal cache miss inserts at the completed top prefix level.
Every ancestor has a shorter prefix, so its weighted miss witness
survives the insertion and the returned row. -/
theorem publicAdaptivePhysicalTerminalStepProgram_preserves_fresh_on_miss
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : ((((CheckedRawCSP L × ℕ) ×
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))) ×
      List (List (List (Fin d)))) ×
        List (List P.K)))
    (old updated : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: updated.rows)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hprior : AreEnteredAdaptiveFramesFresh P f
      old source.1.2 (frame :: rest))
    (hdescending : ArePhysicalStackPrefixesDescending
      (frame :: rest))
    (row : List (Fin d))
    (hresolved :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run source =
          (updated.rows.map List.ofFn,
            ((insertPhysicalTypeProgram d).run
              ((frame.2.1.length, row),
                source.1.2), row))) :
    let result :=
      (publicAdaptivePhysicalTerminalStepProgram
        P L default operation scalar).run
          (source, rest)
    AreEnteredAdaptiveFramesFresh P f updated
      result.2.1.2 result.2.1.1 := by
  have hpriorUpdated : AreEnteredAdaptiveFramesFresh
      P f updated source.1.2 (frame :: rest) :=
    hprior.of_registry_prefix P f old updated
      hprefix source.1.2 (frame :: rest)
  have htail := hpriorUpdated.of_insert_top_level
    P f updated source.1.2 frame rest
      hdescending row
  rw [publicAdaptivePhysicalTerminalStepProgram_run,
    hresolved]
  exact htail.of_return P f updated
    ((insertPhysicalTypeProgram d).run
      ((frame.2.1.length, row), source.1.2))
    rest row

end SymPlGH.Problem.CaiChen
