module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalHit
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedReturn

/-!
# Source-paid terminal no-insertion certified return

An unsupported terminal prefix or exact cache hit returns one
complete weighted type. When the cache remains unchanged, the
physical parent return preserves the projected fold invariant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-paid terminal result with unchanged cache, an exact
returned row, and append-only registry preserves the projected
certified fold state. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_return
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
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hprefix : old.rows <+: updated.rows)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old (old.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      old
      (fun pre =>
        (physicalPinnedNextValuesProgram d default
          operation).run ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (hresult :
      let request : SourcePaidAdaptiveQuerySource P L fallback
          operation :=
        (((source, ((markers, rows), frame.2.1)), cache),
          old.rows.map List.ofFn)
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run
          (request,
            (sourcePaidSuccessorGuardedPrefixQueryProgram P L
              fallback operation default capConstant
              capExponent).run request) =
        (updated.rows.map List.ofFn, (cache, row)))
    (hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated frame.2.1 row)
    (hrowNodup : row.Nodup) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        old.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
      ((base, (markers, rows)),
        (sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  have hreturned := certified_adaptive_physical_return
    P f default operation markers rows old updated
      hprefix frame rest cache row
      hexact.2.1 hexact.2.2 hfresh haligned
      hdepth hnonterminal hrowExact hrowNodup
  have hterminalRun :
      (sourcePaidAdaptiveTerminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, rest) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            (rest, row), cache), row)) := by
    rw [sourcePaidAdaptiveTerminalStepProgram_run]
    exact congrArg (fun result =>
      (result.1,
        (((physicalTypeStackReturnProgram d).run
          (rest, result.2.2), result.2.1), result.2.2)))
      hresult
  dsimp only
  rw [hterminalRun]
  exact ⟨rfl, updated,
    hreturned.1, hreturned.2.1,
    hreturned.2.2.1, hreturned.2.2.2.1,
    hreturned.2.2.2.2.1,
    hreturned.2.2.2.2.2⟩

end SymPlGH.Problem.CaiChen
