module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalStep
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveExactCacheQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalOuterContinuations

/-!
# Unsupported source-paid terminal prefix

The guarded query skips the weighted row printer when the physical
frame has no extension. The terminal action retains the exact
registry and cache and returns the exact empty type row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- An unsupported physical prefix has an exact empty weighted type
in the source-paid terminal result. -/
theorem sourcePaidAdaptiveTerminalResultProgram_exact_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hnone : (prefixExtensionProgram d default operation).run
      ((markers, rows), pre) = none) :
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), pre)), cache),
        registry.rows.map List.ofFn)
    let answer :=
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          request
    let output :=
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run (request, answer)
    output = (registry.rows.map List.ofFn, (cache, [])) ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        registry pre output.2.2 := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), pre)), cache),
      registry.rows.map List.ofFn)
  have hquery :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          request =
        (none, (registry.rows.map List.ofFn, (0, none))) :=
    sourcePaidSuccessorGuardedPrefixQueryProgram_unsupported
      P L fallback operation default capConstant capExponent
      request hnone
  have houtput :
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run
          (request,
            (sourcePaidSuccessorGuardedPrefixQueryProgram P L
              fallback operation default capConstant
              capExponent).run request) =
        (registry.rows.map List.ofFn, (cache, [])) := by
    rw [hquery, sourcePaidAdaptiveTerminalResultProgram_run]
    rfl
  have hunsupported :=
    publicAdaptiveUnsupportedTerminalProgram_exact
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe pre
      cache registry hnone
  simp only [publicAdaptiveUnsupportedTerminalProgram_run]
    at hunsupported
  constructor
  · exact houtput
  · rw [houtput]
    exact hunsupported.2

end SymPlGH.Problem.CaiChen
