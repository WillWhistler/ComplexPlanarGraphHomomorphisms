module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedFold

/-!
# Certified entered pending-child transition

An entered frame with another scanner value schedules one unentered
child. The numeric registry, exact cache, and last row are unchanged.
Exact stack depth and entered nonterminality pay for the bounded
push; weighted alignment and freshness survive the physical action.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The concrete controller preserves its combined source-relative
invariant on an entered frame's pending-child branch. -/
theorem publicAdaptivePhysicalStepProgram_certified_entered_pending
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed,
            ((frame :: rest, cache), lastRow))))
    (hentered : frame.1 = true)
    (value : Fin d)
    (remaining : List (Fin d))
    (hpending : frame.2.2.1 = value :: remaining) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, hfresh,
    haligned, hdepth, hnonterminal, hlast⟩ :=
    hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  let f := originalSplitMarginal P L base hcount
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hpre : frame.2.1.length <
      originalMarginalPrefixArity P L base :=
    hnonterminal frame (by simp) hentered
  have hroom : (frame :: rest).length ≤
      originalMarginalPrefixArity P L base :=
    depthExactPhysicalTypeStack_room_for_child
      frame rest hdepth hpre
  have hstack' : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      ((physicalTypeStackScheduleChildProgram
        d default).run (frame :: rest)).2 :=
    physicalTypeStackScheduleChildProgram_preserves_bounded
      d (originalMarginalPrefixArity P L base)
      default (frame :: rest) hexact.2.2
      hroom (by
        intro current tail heq
        cases heq
        exact hpre)
  have hfresh' : AreEnteredAdaptiveFramesFresh
      P f registry cache
      ((physicalTypeStackScheduleChildProgram
        d default).run (frame :: rest)).2 :=
    hfresh.of_schedule_child P f registry
      cache default frame rest
  have haligned' : IsAlignedAdaptivePhysicalStack
      P f registry nextValues
      ((physicalTypeStackScheduleChildProgram
        d default).run (frame :: rest)).2 :=
    physicalTypeStackScheduleChildProgram_preserves_adaptive_alignment
      P f registry nextValues default frame rest
      haligned hentered value remaining hpending
  have hdepth' : IsDepthExactPhysicalTypeStack
      ((physicalTypeStackScheduleChildProgram
        d default).run (frame :: rest)).2 :=
    physicalTypeStackScheduleChildProgram_preserves_depthExact
      default (frame :: rest) hdepth
  have hnonterminal' :
      AreEnteredPhysicalFramesNonterminal
        (originalMarginalPrefixArity P L base)
        ((physicalTypeStackScheduleChildProgram
          d default).run (frame :: rest)).2 :=
    physicalTypeStackScheduleChildProgram_preserves_nonterminal
      default (frame :: rest) hnonterminal
  rw [publicAdaptivePhysicalStepProgram_run_entered
    P L default operation scalar
      (base, (markers, rows))
      (registry.rows.map List.ofFn)
      frame rest cache lastRow hentered,
    publicAdaptivePhysicalEnteredStepProgram_run,
    physicalTypeEnteredStepProgram_run_pending
      d default frame rest value remaining
      hpending cache lastRow]
  exact ⟨rfl, registry,
    ⟨rfl, hexact.2.1, hstack'⟩,
    hfresh', haligned', hdepth',
    hnonterminal', hlast⟩

/-- Once the root has returned, the source-carrying controller is
the identity; the completed certified state remains certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_empty
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : PublicAdaptivePhysicalFullState P L)
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        state)
    (hempty : state.2.2.1.1 = []) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state) := by
  rw [publicAdaptivePhysicalStepProgram_run_of_empty
    P L default operation scalar state hempty]
  exact hstate

end SymPlGH.Problem.CaiChen
