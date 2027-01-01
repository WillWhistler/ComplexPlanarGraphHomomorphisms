module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedState
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace

/-!
# Literal source-paid nonterminal physical action

The guarded successor query may return unsupported, cached, or
newly supported. Its physical nonterminal resolver returns one call
in the first two cases and enters the frame in the third. An exact
certified successor state pays the rank reserve for entry.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source-paid query feeds the same literal three-branch
physical resolver, with the checked CSP base projected from the
stored packet stack. -/
alias sourcePaidAdaptiveNonterminalStepProgram_run_cases := SymPlGH.Problem.CaiChen.sourcePaidAdaptiveNonterminalStepProgram_run_branches

/-- A certified nonterminal source-paid query performs exactly one
physical call and no cache insertion. The post-state's exact cache
and bounded stack pay the reserve required when a frame is entered. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_action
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
    (rows : List (List (Fin d)))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = false)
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
          (sourcePaidAdaptiveNonterminalStepProgram P L fallback
            operation default capConstant capExponent).run
              (request, (frame :: rest, lastRow)))) :
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache), printed)
    AdaptivePhysicalAction d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source)
      ((frame :: rest, cache), lastRow)
      ((sourcePaidAdaptiveNonterminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, (frame :: rest, lastRow))).2
      1 0 := by
  let request : SourcePaidAdaptiveQuerySource P L fallback
    operation :=
    (((source, ((markers, rows), frame.2.1)), cache), printed)
  obtain ⟨_, updated, hexact, _, _, _, _, _⟩ := hpost
  have hreserve :
      adaptivePhysicalSearchReserve
        ((sourcePaidAdaptiveNonterminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, (frame :: rest, lastRow))).2 ≤
        adaptivePhysicalSearchReserveLimit d
          (sourcePaidSuccessorPrefixArity P L fallback
            operation source) :=
    adaptivePhysicalSearchReserve_le_limit P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated _ hexact.2.1 hexact.2.2
  cases hquery :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          request with
  | mk full answer =>
      rcases answer with ⟨nextPrinted, name, hit⟩
      cases full with
      | none =>
          dsimp only
          rw [sourcePaidAdaptiveNonterminalStepProgram_run_cases]
          dsimp only [request] at hquery
          simp only [hquery, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte, List.drop_one]
          exact .returnWithoutInsert frame rest cache
            lastRow (hit.getD []) hflag
      | some fullRow =>
          cases hit with
          | some names =>
              dsimp only
              rw [sourcePaidAdaptiveNonterminalStepProgram_run_cases]
              dsimp only [request] at hquery
              simp only [hquery, Option.isSome_some,
                ↓reduceIte, List.drop_one, Option.getD_some]
              exact .returnWithoutInsert frame rest cache
                lastRow names hflag
          | none =>
              have hqueryExpanded := hquery
              dsimp only [request] at hqueryExpanded
              let scanned :=
                (physicalPinnedNextValuesProgram d default
                  operation).run ((markers, rows), frame.2.1)
              have hnext : scanned.length ≤ d := by
                simpa only [scanned, Fintype.card_fin] using
                  (physicalPinnedNextValuesProgram_nodup d
                    default operation markers rows
                    frame.2.1).length_le_card
              have hafter :
                  adaptivePhysicalSearchReserve
                    (((physicalTypeStackEnteredFrame frame
                        scanned :: rest, cache), lastRow) :
                      PhysicalTypeSearchState d) ≤
                    adaptivePhysicalSearchReserveLimit d
                      (sourcePaidSuccessorPrefixArity P L
                        fallback operation source) := by
                have hreserve' :
                    adaptivePhysicalSearchReserve
                      (((physicalTypeStackEnterFromFrameProgram
                          d default operation).run
                            (request.1.1.2.1, frame :: rest),
                        request.1.2), lastRow) ≤
                      adaptivePhysicalSearchReserveLimit d
                        (sourcePaidSuccessorPrefixArity P L
                          fallback operation source) := by
                  simpa only [sourcePaidAdaptiveNonterminalStepProgram_run_cases,
                    hquery, Option.isSome_some, ↓reduceIte,
                    Option.isSome_none, Bool.false_eq_true]
                    using hreserve
                simpa only [request,
                  physicalTypeStackEnterFromFrameProgram_run,
                  scanned] using hreserve'
              dsimp only
              rw [sourcePaidAdaptiveNonterminalStepProgram_run_cases]
              simp only [hqueryExpanded, Option.isSome_some,
                ↓reduceIte, Option.isSome_none,
                Bool.false_eq_true,
                physicalTypeStackEnterFromFrameProgram_run]
              exact .enter frame rest cache lastRow scanned
                hflag hnext hafter

end SymPlGH.Problem.CaiChen
