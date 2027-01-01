module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalNonterminalStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeEnteredStep

/-!
# Entered-frame actions with a growing ray registry

An entered physical frame schedules its next child or finalizes its
completed child rows. Both actions leave the numeric registry
unchanged. The costed physical machine is lifted over that
registry, and its two branch equations produce literal adaptive
action certificates.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

noncomputable abbrev CaiChenAdaptivePhysicalEnteredStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
open CaiChenAdaptivePhysicalEnteredStep

/-- Apply the entered-frame machine to the physical stack,
cache, and last row while carrying the weighted-ray registry. -/
noncomputable def publicAdaptivePhysicalEnteredStepProgram
    {d : ℕ} (P : Presentation d)
    (default : Fin d) :
    Program (AdaptivePhysicalSearchState P)
      (AdaptivePhysicalSearchState P)
      (adaptivePhysicalSearchStateEncoding P)
      (adaptivePhysicalSearchStateEncoding P) := by
  let In := adaptivePhysicalSearchStateEncoding P
  let G := Registry P
  let S := physicalTypeSearchStateEncoding d
  let registry : Program _ (List (List P.K)) In G :=
    projectFirst G S
  let mutable : Program _
      (PhysicalTypeSearchState d) In S :=
    projectSecond G S
  exact registry.fanout
    ((physicalTypeEnteredStepProgram d default).comp mutable)

/-- The entered-step program leaves the ray registry unchanged and applies the entered step of the
    physical type search to the search state. -/
@[simp] theorem publicAdaptivePhysicalEnteredStepProgram_run
    {d : ℕ} (P : Presentation d)
    (default : Fin d)
    (registry : List (List P.K))
    (state : PhysicalTypeSearchState d) :
    (publicAdaptivePhysicalEnteredStepProgram
      P default).run (registry, state) =
      (registry,
        (physicalTypeEnteredStepProgram
          d default).run state) := by
  rfl

/-- A pending child value pushes one fresh unentered frame. The
registry and cache are both unchanged. -/
theorem publicAdaptivePhysicalEnteredStepProgram_schedule_action
    {d n : ℕ} (P : Presentation d)
    (default : Fin d)
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (value : Fin d)
    (remaining : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = value :: remaining) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry, ((frame :: rest, cache), lastRow))
    result.1 = registry ∧
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        result.2 0 0 := by
  rw [publicAdaptivePhysicalEnteredStepProgram_run,
    physicalTypeEnteredStepProgram_run_pending
      d default frame rest value remaining
      hpending cache lastRow,
    physicalTypeStackScheduleChildProgram_run]
  simp only [hpending]
  exact ⟨trivial, .schedule frame rest cache lastRow
    value remaining hflag hpending⟩

/-- Finalizing an exhausted entered frame inserts one physical
cache row and returns the union of its already returned children.
Exactness of this weighted row is a separate frame obligation. -/
theorem publicAdaptivePhysicalEnteredStepProgram_finalize_action
    {d n : ℕ} (P : Presentation d)
    (default : Fin d)
    (registry : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hindex : frame.2.1.length < cache.length) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry, ((frame :: rest, cache), lastRow))
    result.1 = registry ∧
      AdaptivePhysicalAction d n
        ((frame :: rest, cache), lastRow)
        result.2 0 1 := by
  let row := (typeUnionProgram d).run frame.2.2.2
  let cache' := (insertPhysicalTypeProgram d).run
    ((frame.2.1.length, row), cache)
  have hcache : cache'.flatten.length =
      cache.flatten.length + 1 :=
    insertPhysicalTypeProgram_total_rows_succ
      d frame.2.1.length row cache hindex
  rw [publicAdaptivePhysicalEnteredStepProgram_run,
    physicalTypeEnteredStepProgram_run_final
      d default frame rest hpending cache lastRow,
    physicalTypeStackFinalizeProgram_run]
  exact ⟨rfl,
    .finalize frame rest cache cache' lastRow row
      hflag hpending hcache⟩

end SymPlGH.Problem.CaiChen
