module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalEnteredStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalScannerCoverage

/-!
# Exact weighted finalization of a physical frame

The scanner-aligned child rows and its support coverage give an exact
weighted parent row at an exhausted frame. A genuine new type is
inserted in the partial cache, preserving cache exactness. The
physical stack bound pays for returning that row to the
parent. The current registry is carried unchanged by finalization.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- An exhausted entered frame with exact weighted child rows
inserts an exact new parent type. The new-type and nonempty
conditions are supplied by the preceding genuine cache miss; the
scanner alignment and source frame supply semantic closure. -/
theorem publicAdaptivePhysicalEnteredStepProgram_finalize_exact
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
    (haligned : AreExactAdaptiveChildRows P
      (originalSplitMarginal P L base hcount)
      registry frame.2.1
      ((physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), frame.2.1))
      frame.2.2.2)
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hstack : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hroom : ∀ parent tail,
      rest = parent :: tail →
        parent.2.2.2.length < d)
    (hnonempty :
      (typeUnionProgram d).run
        frame.2.2.2 ≠ [])
    (hnew : ((typeUnionProgram d).run
      frame.2.2.2).toFinset ∉
        (cache[frame.2.1.length]?.getD []).map
          List.toFinset) :
    let result :=
      (publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))
    IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry result ∧
      AdaptivePhysicalAction d
        (originalMarginalPrefixArity P L base)
        ((frame :: rest, cache), lastRow)
        result.2 0 1 := by
  let f := originalSplitMarginal P L base hcount
  let row := (typeUnionProgram d).run frame.2.2.2
  have hexact : IsExactAdaptiveTypeRow P f
      registry frame.2.1 row :=
    (originalMarginalSparseTypeUnion_exact
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe
      registry frame.2.1 hpreLength
      frame.2.2.2 haligned).1
  have hnodup : row.Nodup :=
    typeUnionProgram_run_nodup d frame.2.2.2
  have hindex : frame.2.1.length < cache.length := by
    rw [hcache.1]
    omega
  have hcache' : IsExactAdaptiveTypeCache P f
      registry
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)) :=
    insertPhysicalTypeProgram_preserves_exact_adaptive
      P f registry cache hcache
      frame.2.1.length hindex frame.2.1 row
      rfl hexact hnodup hnonempty hnew
  have hstack' : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.1 :=
    physicalTypeStackFinalizeProgram_stack_bounded
      d (originalMarginalPrefixArity P L base)
      frame rest hstack hroom cache
  have hcount :
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)).flatten.length =
        cache.flatten.length + 1 :=
    insertPhysicalTypeProgram_total_rows_succ
      d frame.2.1.length row cache hindex
  rw [publicAdaptivePhysicalEnteredStepProgram_run,
    physicalTypeEnteredStepProgram_run_final
      d default frame rest hpending cache lastRow,
    physicalTypeStackFinalizeProgram_run]
  exact ⟨⟨rfl, hcache', hstack'⟩,
    .finalize frame rest cache
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache))
      lastRow row hentered hpending hcount⟩

end SymPlGH.Problem.CaiChen
