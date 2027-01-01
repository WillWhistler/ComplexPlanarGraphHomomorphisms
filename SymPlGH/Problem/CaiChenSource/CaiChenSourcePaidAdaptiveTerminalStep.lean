module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveResolverProjection

/-!
# Source-paid adaptive terminal action

The guarded prefix query executes the weighted successor row printer
only on supported prefixes. On a supported terminal prefix, the old
physical cache resolver handles hit or miss. On failure, the result
retains the registry and cache and returns an empty type row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev Row_caiChenSourcePaidAdaptiveTerminalStep (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev CaiChenSourcePaidAdaptiveTerminalStep.Cache (d : ℕ) :=
  listBitEncoding (listBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d))
open CaiChenSourcePaidAdaptiveTerminalStep
noncomputable abbrev CaiChenSourcePaidAdaptiveTerminalStep.Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
noncomputable abbrev CaiChenSourcePaidAdaptiveTerminalStep.Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d))

/-- Resolve a guarded terminal query without entering the singleton
cache-insertion branch when the physical extension was absent. -/
noncomputable def sourcePaidAdaptiveTerminalResultProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d) :
    Program
      (SourcePaidAdaptiveQuerySource P L fallback operation ×
        SourcePaidAdaptiveQueryAnswer P)
      (List (List P.K) ×
        (List (List (List (Fin d))) × List (Fin d)))
      (prodBitEncoding
        (sourcePaidAdaptiveQuerySourceEncoding P L fallback
          operation)
        (sourcePaidAdaptiveQueryAnswerEncoding P))
      (Result P) := by
  let Source := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let Answer := sourcePaidAdaptiveQueryAnswerEncoding P
  let In := prodBitEncoding Source Answer
  let source : Program _ (SourcePaidAdaptiveQuerySource P L
      fallback operation) In Source :=
    projectFirst Source Answer
  let answer : Program _ (SourcePaidAdaptiveQueryAnswer P)
      In Answer :=
    projectSecond Source Answer
  let registry : Program _ (List (List P.K)) In (Registry P) :=
    (projectSecond
      (prodBitEncoding
        (prodBitEncoding
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (prodBitEncoding
            (prodBitEncoding (listBitEncoding unitBitEncoding)
              (listBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d))) (Row_caiChenSourcePaidAdaptiveTerminalStep d)))
        (Cache d)) (Registry P)).comp source
  let cache : Program _ (List (List (List (Fin d))))
      In (Cache d) :=
    (projectSecond
      (prodBitEncoding
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (prodBitEncoding
          (prodBitEncoding (listBitEncoding unitBitEncoding)
            (listBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d))) (Row_caiChenSourcePaidAdaptiveTerminalStep d)))
      (Cache d)).comp
        ((projectFirst _ (Registry P)).comp source)
  let noAnswer : Program _
      (List (List P.K) ×
        (List (List (List (Fin d))) × List (Fin d)))
      In (Result P) :=
    registry.fanout
      (cache.fanout (constant In (Row_caiChenSourcePaidAdaptiveTerminalStep d) []))
  let extension : Program _ (Option (List (Fin d)))
      In (optionBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d)) :=
    (projectFirst (optionBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d))
      (prodBitEncoding (Registry P)
        (prodBitEncoding natBitEncoding
          (optionBitEncoding (Row_caiChenSourcePaidAdaptiveTerminalStep d))))).comp answer
  let flag : Program _ Bool In boolBitEncoding :=
    (optionIsSome (Row_caiChenSourcePaidAdaptiveTerminalStep d)).comp extension
  let yes := sourcePaidAdaptiveTerminalResolveProgram P L
    fallback operation default
  exact (selectByBool (Result P)).comp
    (flag.fanout (yes.fanout noAnswer))

/-- When the guarded query found a class, the terminal result is the resolved terminal query;
    otherwise it is the source's registry and cache with an empty row. -/
@[simp] theorem sourcePaidAdaptiveTerminalResultProgram_run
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
      (sourcePaidAdaptiveTerminalResolveProgram P L fallback
        operation default).run (source, answer)
    else (source.2, (source.1.2, [])) := by
  rfl

/-- One terminal adaptive action uses the source-paid weighted
query and returns the selected row through the physical parent
stack. -/
noncomputable def sourcePaidAdaptiveTerminalStepProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ) :
    Program
      (SourcePaidAdaptiveQuerySource P L fallback operation ×
        List (PhysicalTypeStackFrame d))
      (AdaptivePhysicalSearchState P)
      (prodBitEncoding
        (sourcePaidAdaptiveQuerySourceEncoding P L fallback
          operation)
        (physicalTypeStackEncoding d))
      (adaptivePhysicalSearchStateEncoding P) := by
  let Source := sourcePaidAdaptiveQuerySourceEncoding P L fallback
    operation
  let Stack := physicalTypeStackEncoding d
  let In := prodBitEncoding Source Stack
  let source : Program _ (SourcePaidAdaptiveQuerySource P L
      fallback operation) In Source :=
    projectFirst Source Stack
  let rest : Program _ (List (PhysicalTypeStackFrame d))
      In Stack :=
    projectSecond Source Stack
  let result : Program _
      (List (List P.K) ×
        (List (List (List (Fin d))) × List (Fin d)))
      In (Result P) :=
    (sourcePaidAdaptiveTerminalResultProgram P L fallback
      operation default).comp
        (source.fanout
          ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant capExponent).comp
              source))
  let registry : Program _ (List (List P.K))
      In (Registry P) :=
    (projectFirst (Registry P)
      (prodBitEncoding (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d))).comp result
  let cacheRow : Program _
      (List (List (List (Fin d))) × List (Fin d))
      In (prodBitEncoding (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d)) :=
    (projectSecond (Registry P)
      (prodBitEncoding (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d))).comp result
  let cache : Program _ (List (List (List (Fin d))))
      In (Cache d) :=
    (projectFirst (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d)).comp cacheRow
  let row : Program _ (List (Fin d)) In (Row_caiChenSourcePaidAdaptiveTerminalStep d) :=
    (projectSecond (Cache d) (Row_caiChenSourcePaidAdaptiveTerminalStep d)).comp cacheRow
  let returned : Program _ (List (PhysicalTypeStackFrame d))
      In Stack :=
    (physicalTypeStackReturnProgram d).comp
      (rest.fanout row)
  exact registry.fanout
    ((returned.fanout cache).fanout row)

/-- The terminal step program returns the result of the guarded prefix query to the stack. -/
@[simp] theorem sourcePaidAdaptiveTerminalStepProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidAdaptiveQuerySource P L fallback
      operation)
    (rest : List (PhysicalTypeStackFrame d)) :
    (sourcePaidAdaptiveTerminalStepProgram P L fallback
      operation default capConstant capExponent).run
        (source, rest) =
      let answer :=
        (sourcePaidSuccessorGuardedPrefixQueryProgram P L
          fallback operation default capConstant capExponent).run
            source
      let result :=
        (sourcePaidAdaptiveTerminalResultProgram P L fallback
          operation default).run (source, answer)
      (result.1,
        (((physicalTypeStackReturnProgram d).run
            (rest, result.2.2), result.2.1), result.2.2)) := by
  rfl

end SymPlGH.Problem.CaiChen
