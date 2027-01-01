module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
/-!
# Physical action emitted by an entered controller frame

An entered frame either schedules one pending child or finalizes its
exact returned child types. The certified cache length and entered
nonterminality supply the valid insertion level in the final case.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every entered source-carrying controller transition is one
literal certified physical action. -/
theorem publicAdaptivePhysicalStepProgram_certified_entered_action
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
          (printed, ((frame :: rest, cache), lastRow))))
    (hentered : frame.1 = true) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (originalMarginalPrefixArity P L base)
        ((frame :: rest, cache), lastRow)
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))).2.2
        calls misses := by
  obtain ⟨_, registry, hexact, _, _, _,
    hnonterminal, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  rw [publicAdaptivePhysicalStepProgram_run_entered
    P L default operation scalar
      (base, (markers, rows))
      (registry.rows.map List.ofFn)
      frame rest cache lastRow hentered]
  cases hpending : frame.2.2.1 with
  | nil =>
      have hindex : frame.2.1.length < cache.length := by
        have hlt := hnonterminal frame (by simp)
          hentered
        rw [hexact.2.1.1]
        omega
      have haction :=
        publicAdaptivePhysicalEnteredStepProgram_finalize_action
          (n := originalMarginalPrefixArity P L base)
          P default (registry.rows.map List.ofFn)
          frame rest cache lastRow hentered
          hpending hindex
      exact ⟨0, 1, haction.2⟩
  | cons value remaining =>
      have haction :=
        publicAdaptivePhysicalEnteredStepProgram_schedule_action
          (n := originalMarginalPrefixArity P L base)
          P default (registry.rows.map List.ofFn)
          frame rest cache lastRow value remaining
          hentered hpending
      exact ⟨0, 0, haction.2⟩

end SymPlGH.Problem.CaiChen
