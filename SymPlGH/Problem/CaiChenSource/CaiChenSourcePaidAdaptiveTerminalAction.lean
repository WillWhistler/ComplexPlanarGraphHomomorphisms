module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalAction

/-!
# Literal source-paid terminal physical action

The terminal query returns a row to its parent. Unsupported
extensions and cache hits keep the old cache; a supported miss
inserts one singleton row. Certified pre- and post-states pay the
cache index and rank reserve for the insertion.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Fully expanded physical result of the source-paid terminal
resolver, with its support guard and exact-cache hit branch. -/
theorem sourcePaidAdaptiveTerminalResultProgram_run_cases
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation)
    (answer : SourcePaidAdaptiveQueryAnswer P) :
    (sourcePaidAdaptiveTerminalResultProgram P L fallback
      operation default).run (source, answer) =
      if answer.1.isSome then
        if answer.2.2.2.isSome then
          (answer.2.1, (source.1.2, answer.2.2.2.getD []))
        else
          let row := [((boundedLabelProgram d).run
            answer.2.2.1).getD default]
          (answer.2.1,
            ((insertPhysicalTypeProgram d).run
              ((source.1.1.2.2.length, row), source.1.2),
              row))
      else (source.2, (source.1.2, [])) := by
  cases hsupport : answer.1.isSome <;>
    simp [sourcePaidAdaptiveTerminalResultProgram_run,
      sourcePaidAdaptiveTerminalResolveProgram_run,
      sourcePaidAdaptiveQueryResolverSourceProgram_run,
      publicAdaptiveTerminalResolvedQueryProgram_run,
      adaptiveExactCacheHitFlag, adaptiveExactCacheHitResult,
      publicAdaptiveTerminalCacheMissProgram_run, hsupport]

/-- A certified terminal source-paid step processes one physical
call. It inserts a cache row exactly in the supported miss branch. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_action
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
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState P L
      (source.val.1, source.val.2.length) hcount markers
      rows default operation
        (((source.val.1, source.val.2.length),
          (markers, rows)),
          (printed, ((frame :: rest, cache), lastRow))))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length = markers.length)
    (hpost :
      let request : SourcePaidAdaptiveQuerySource P L fallback
          operation :=
        (((source, ((markers, rows), frame.2.1)), cache),
          printed)
      IsCertifiedAdaptivePhysicalFoldState P L
        (source.val.1, source.val.2.length) hcount
        markers rows default operation
        (((source.val.1, source.val.2.length),
          (markers, rows)),
          (sourcePaidAdaptiveTerminalStepProgram P L fallback
            operation default capConstant capExponent).run
              (request, rest))) :
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache), printed)
    ∃ misses,
      AdaptivePhysicalAction d
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source)
        ((frame :: rest, cache), lastRow)
        ((sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)).2
        1 misses := by
  let request : SourcePaidAdaptiveQuerySource P L fallback
    operation :=
    (((source, ((markers, rows), frame.2.1)), cache), printed)
  obtain ⟨_, old, hexactOld, _, _, _, _, _⟩ := hstate
  obtain ⟨_, updated, hexact, _, _, _, _, _⟩ := hpost
  have hindex : frame.2.1.length < cache.length := by
    rw [hexactOld.2.1.1, hterminal, hlen]
    exact Nat.lt_succ_self _
  have hreserve :
      adaptivePhysicalSearchReserve
        ((sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)).2 ≤
        adaptivePhysicalSearchReserveLimit d
          (sourcePaidSuccessorPrefixArity P L fallback
            operation source) :=
    adaptivePhysicalSearchReserve_le_limit P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated _ hexact.2.1 hexact.2.2
  cases hanswer :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          request with
  | mk full payload =>
      rcases payload with ⟨nextPrinted, name, hit⟩
      cases full with
      | none =>
          have hanswerExpanded := hanswer
          dsimp only [request] at hanswerExpanded
          dsimp only
          rw [sourcePaidAdaptiveTerminalStepProgram_run]
          simp only [hanswerExpanded,
            sourcePaidAdaptiveTerminalResultProgram_run_cases,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact ⟨0, .returnWithoutInsert frame rest cache
            lastRow [] hflag⟩
      | some fullRow =>
          cases hit with
          | some names =>
              have hanswerExpanded := hanswer
              dsimp only [request] at hanswerExpanded
              dsimp only
              rw [sourcePaidAdaptiveTerminalStepProgram_run]
              simp only [hanswerExpanded,
                sourcePaidAdaptiveTerminalResultProgram_run_cases,
                Option.isSome_some, ↓reduceIte]
              exact ⟨0, .returnWithoutInsert frame rest cache
                lastRow names hflag⟩
          | none =>
              let row : List (Fin d) :=
                [((boundedLabelProgram d).run name).getD
                  default]
              let cache' :=
                (insertPhysicalTypeProgram d).run
                  ((frame.2.1.length, row), cache)
              have hcountCache : cache'.flatten.length =
                  cache.flatten.length + 1 :=
                insertPhysicalTypeProgram_total_rows_succ d
                  frame.2.1.length row cache hindex
              have hstepRun :
                  ((sourcePaidAdaptiveTerminalStepProgram P L
                    fallback operation default capConstant
                    capExponent).run (request, rest)).2 =
                    (((physicalTypeStackReturnProgram d).run
                      (rest, row), cache'), row) := by
                rw [sourcePaidAdaptiveTerminalStepProgram_run]
                simpa only [sourcePaidAdaptiveTerminalResultProgram_run_cases,
                  hanswer, Option.isSome_some, ↓reduceIte,
                  Option.isSome_none, Bool.false_eq_true,
                  request, row, cache']
              have hafter :
                  adaptivePhysicalSearchReserve
                    ((((physicalTypeStackReturnProgram d).run
                        (rest, row), cache'), row) :
                      PhysicalTypeSearchState d) ≤
                    adaptivePhysicalSearchReserveLimit d
                      (sourcePaidSuccessorPrefixArity P L
                        fallback operation source) := by
                rw [hstepRun] at hreserve
                exact hreserve
              dsimp only
              rw [hstepRun]
              exact ⟨1, .terminal frame rest cache cache'
                lastRow row hflag hcountCache hafter⟩

end SymPlGH.Problem.CaiChen
