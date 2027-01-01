module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedAlignment

/-!
# Certified weighted finalization of an entered adaptive frame

The physical scanner partition and exact returned child rows supply
the sparse-union premise. The saved miss witness proves the union row
is new at its cache level. The concrete finalization inserts one
exact row, returns it to the parent, and preserves all entered
ancestor witnesses. Stack room and exact partial-cache hypotheses
remain explicit resources of the scheduler.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement

/-- An exhausted entered frame finalizes from weighted stack
alignment and the actual miss witnesses. No complete type cache or
precomputed ray table is used. -/
theorem publicAdaptivePhysicalEnteredStepProgram_finalize_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hpreLength : frame.2.1.length <
      originalMarginalPrefixArity P L base)
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hstack : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hroom : ∀ parent tail,
      rest = parent :: tail →
        parent.2.2.2.length < d)
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest)) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))
    IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry result ∧
    AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry result.2.1.2 result.2.1.1 ∧
    IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      result.2.1.1 ∧
    AdaptivePhysicalAction d
      (originalMarginalPrefixArity P L base)
      ((frame :: rest, cache), lastRow)
      result.2 0 1 := by
  let f := originalSplitMarginal P L base hcount
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hchildren : AreExactAdaptiveChildRows
      P f registry frame.2.1
      (nextValues frame.2.1)
      frame.2.2.2 :=
    alignedAdaptivePhysicalTypeFrame_final_children
      P f registry nextValues frame
      hentered hpending haligned.1
  have htopFresh : IsFreshAdaptiveFrame P f
      registry cache frame :=
    hfresh frame (by simp) hentered
  have hdescending :
      ArePhysicalStackPrefixesDescending
        (frame :: rest) :=
    alignedAdaptivePhysicalStackFrom_descending
      P f registry nextValues none
      (frame :: rest) haligned
  have hresult :=
    publicAdaptivePhysicalEnteredStepProgram_finalize_exact_of_fresh
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe
      registry frame rest cache lastRow
      hentered hpending hpreLength hchildren
      hcache hstack hroom htopFresh
  have hfreshResult :=
    publicAdaptivePhysicalEnteredStepProgram_preserves_fresh
      P f registry default cache frame rest lastRow
      hfresh hdescending
  have hexactRow : IsExactAdaptiveTypeRow P f
      registry frame.2.1
      ((typeUnionProgram d).run frame.2.2.2) :=
    (originalMarginalSparseTypeUnion_exact
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe
      registry frame.2.1 hpreLength
      frame.2.2.2 hchildren).1
  have halignedResult : IsAlignedAdaptivePhysicalStack
      P f registry nextValues
      ((publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))).2.1.1 := by
    rw [publicAdaptivePhysicalEnteredStepProgram_run,
      physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache lastRow]
    exact physicalTypeStackFinalizeProgram_preserves_adaptive_alignment
      P f registry nextValues frame rest cache
      haligned hexactRow
  exact ⟨hresult.1, hfreshResult,
    halignedResult, hresult.2⟩

end SymPlGH.Problem.CaiChen
