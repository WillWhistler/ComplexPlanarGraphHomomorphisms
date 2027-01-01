module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOAdaptiveMarginalQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
/-!
# Certified terminal cache insertion under paper BO

The physical terminal miss inserts the registered singleton type and
returns that same exact row. Paper Block Orthogonality supplies the
ray capacity for each original-language marginal. The support frame,
exact scalar program and prior exact cache are explicit resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the terminal cache miss program is exact. -/
theorem publicAdaptiveTerminalCacheMissProgram_exact_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (default : Fin d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (frame : List Unit × List (List (Fin d)))
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (htuple : nonplanarRowVector
      (originalSplitMarginal P L base hcount)
        tuple ≠ 0)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (answer : Option (List (Fin d)) ×
      (List (List P.K) ×
        (ℕ × Option (List (Fin d)))))
    (hregistry : answer.2.1 =
      (registry.registerOfPaperBO P L hBO
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).1.rows.map
            List.ofFn)
    (hname : answer.2.2.1 =
      (registry.registerOfPaperBO P L hBO
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).2.val)
    (hmiss : (firstCachedTypeProgram d).run
      ((registry.registerOfPaperBO P L hBO
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable
          P L base hcount) tuple htuple).2,
        cache[(List.ofFn tuple).length]?.getD []) =
          none) :
    let selected := registry.registerOfPaperBO P L hBO
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable
        P L base hcount) tuple htuple
    let result :=
      (publicAdaptiveTerminalCacheMissProgram
        P L default).run
          (((((base, (frame, List.ofFn tuple)),
            cache), registry.rows.map List.ofFn),
            answer))
    result =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length,
            [selected.2]), cache), [selected.2])) ∧
    IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      selected.1 result.2.1 ∧
    PhysicalAdaptiveCallTrace d .terminalMiss
      cache result.2.1 ∧
    cache.flatten.length <
      result.2.1.flatten.length ∧
    result.2.1.flatten.length ≤
      (originalMarginalPrefixArity P L base + 1) *
        2 ^ d := by
  let f := originalSplitMarginal P L base hcount
  let hf := originalSplitMarginal_realizable
    P L base hcount
  let selected := registry.registerOfPaperBO P L hBO
    f hf tuple htuple
  have hindex : (List.ofFn tuple).length <
      cache.length := by
    rw [hcache.1]
    simp
  have hprefix : registry.rows <+:
      selected.1.rows :=
    registry.rows_prefix_registerWithRayBound P f _
      tuple htuple
  have hcache' : IsExactAdaptiveTypeCache P f
      selected.1 cache :=
    hcache.of_registry_prefix P f registry
      selected.1 hprefix cache
  have hexact : IsExactAdaptiveTypeRow P f
      selected.1 (List.ofFn tuple)
        [selected.2] :=
    adaptiveTerminalType_exact_of_paperBO P L hBO f hf
      registry tuple htuple
  have hnew := firstCachedTypeProgram_miss_new_type
    d selected.2
      (cache[(List.ofFn tuple).length]?.getD [])
      [selected.2] (by simp) hmiss
  have hpreserved :=
    insertPhysicalTypeProgram_preserves_exact_adaptive
      P f selected.1 cache hcache'
      (List.ofFn tuple).length hindex
      (List.ofFn tuple) [selected.2] rfl
      hexact (by simp) (by simp) hnew
  have hstrict :=
    insertPhysicalTypeProgram_strict_bounded_adaptive
      P f selected.1 cache hcache'
      (List.ofFn tuple).length hindex
      (List.ofFn tuple) [selected.2] rfl
      hexact (by simp) selected.2 (by simp)
      hmiss
  have hrun :
      (publicAdaptiveTerminalCacheMissProgram
        P L default).run
          (((((base, (frame, List.ofFn tuple)),
            cache), registry.rows.map List.ofFn),
            answer)) =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length,
            [selected.2]), cache), [selected.2])) := by
    rw [publicAdaptiveTerminalCacheMissProgram_run,
      hregistry, hname,
      boundedLabelProgram_of_fin]
    rfl
  rw [hrun]
  refine ⟨rfl, hpreserved, ?_, hstrict.1,
    hstrict.2⟩
  exact .terminalMiss cache (List.ofFn tuple).length
    [selected.2] hindex

end SymPlGH.Problem.CaiChen
