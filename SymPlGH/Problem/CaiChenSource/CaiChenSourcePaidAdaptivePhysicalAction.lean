module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedEnteredAction

/-!
# Literal action of the full source-paid physical step

The entered branch uses the physical-only action theorem.
An unentered top frame selects the source-paid terminal or
nonterminal action. Certified pre- and post-states supply the
cache and rank facts needed by those concrete branches.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Every nonempty full source-paid controller step is one literal
physical action. The certified post-state is a separate premise so
this action theorem can be applied to any valid exact-row client. -/
theorem sourcePaidAdaptivePhysicalStepProgram_certified_action
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
    (rows : List (List (Fin d)))
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default state)
    (hnonempty : state.2.2.1.1 ≠ [])
    (hpost : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            state)) :
    ∃ calls misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source)
        state.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            state).2.2
        calls misses := by
  rcases state with
    ⟨static, ⟨printed, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  obtain ⟨hstatic, hOld⟩ := hstate
  change static = (source, (markers, rows)) at hstatic
  subst static
  cases stack with
  | nil => exact False.elim (hnonempty rfl)
  | cons frame rest =>
      cases hflag : frame.1 with
      | true =>
          let scalar : Program
              (OriginalMarginalRowContext P L × Fin d) P.K
              (prodBitEncoding
                (originalMarginalRowContextEncoding P L)
                (finBitEncoding d)) P.bitEncoding :=
            constant _ P.bitEncoding 0
          obtain ⟨calls, misses, haction⟩ :=
            publicAdaptivePhysicalStepProgram_certified_entered_action
              P L default operation scalar
              (source.val.1, source.val.2.length) hcount
              markers rows printed frame rest cache lastRow
              hOld hflag
          refine ⟨calls, misses, ?_⟩
          rw [publicAdaptivePhysicalStepProgram_run_entered
            P L default operation scalar
            ((source.val.1, source.val.2.length),
              (markers, rows)) printed frame rest cache
            lastRow hflag]
            at haction
          rw [sourcePaidAdaptivePhysicalStepProgram_run]
          simp only [List.head?_cons, Option.isSome_some,
            Option.getD_some, hflag, Bool.not_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          exact haction
      | false =>
          rw [sourcePaidAdaptivePhysicalStepProgram_run]
            at hpost ⊢
          simp only [List.head?_cons, Option.isSome_some,
            Option.getD_some, hflag, Bool.not_false,
            Bool.and_true, ↓reduceIte] at hpost ⊢
          rw [sourcePaidAdaptivePhysicalUnenteredStepProgram_run_top]
            at hpost ⊢
          by_cases hterminal : frame.2.1.length =
              markers.length
          · simp only [hterminal, decide_true, ↓reduceIte]
              at hpost ⊢
            obtain ⟨misses, haction⟩ :=
              sourcePaidAdaptiveTerminalStepProgram_certified_action
                P L fallback operation default capConstant
                capExponent source hcount markers hlen rows
                printed frame rest cache lastRow hOld hflag
                hterminal hpost.2
            exact ⟨1, misses, haction⟩
          · simp only [hterminal, decide_false]
              at hpost ⊢
            exact ⟨1, 0,
              sourcePaidAdaptiveNonterminalStepProgram_certified_action
                P L fallback operation default capConstant
                capExponent source hcount markers rows printed
                frame rest cache lastRow hflag hpost.2⟩

end SymPlGH.Problem.CaiChen
