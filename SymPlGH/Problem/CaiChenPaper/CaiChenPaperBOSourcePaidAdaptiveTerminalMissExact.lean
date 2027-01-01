module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalStep
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorPrefixQuery
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOCertifiedTerminalMiss

/-!
# Exact supported source-paid terminal miss under paper BO

A supported full prefix has one weighted type. When the guarded
source-paid query misses the current cache, the physical terminal
resolver inserts that singleton type and returns it exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- A supported terminal miss extends the actual ray registry,
inserts an exact singleton cache row, and returns that same row. -/
theorem sourcePaidAdaptiveTerminalResultProgram_exact_miss_complete_of_frame_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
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
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (tuple : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L fallback
      operation source tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache)
    (hsome : (prefixExtensionProgram d default operation).run
      ((markers, rows), List.ofFn tuple) ≠ none)
    (hmiss :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), List.ofFn tuple)),
            cache), registry.rows.map List.ofFn)).2.2.2 = none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount),
      let querySource :=
        (((source, ((markers, rows), List.ofFn tuple)), cache),
          registry.rows.map List.ofFn)
      let answer :=
        (sourcePaidSuccessorGuardedPrefixQueryProgram P L
          fallback operation default capConstant capExponent).run
            querySource
      let result :=
        (sourcePaidAdaptiveTerminalResultProgram P L fallback
          operation default).run (querySource, answer)
      let row := result.2.2
      result = (updated.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length, row), cache), row)) ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated result.2.1 ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated (List.ofFn tuple) row ∧
      row.Nodup := by
  let base := (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  let querySource :=
    (((source, ((markers, rows), List.ofFn tuple)), cache),
      registry.rows.map List.ofFn)
  let answer := (sourcePaidSuccessorGuardedPrefixQueryProgram
    P L fallback operation default capConstant capExponent).run
      querySource
  let result := (sourcePaidAdaptiveTerminalResultProgram P L
    fallback operation default).run (querySource, answer)
  obtain ⟨fullRow, chosen, hchosen, hquery,
    hprinted, hprefix⟩ :=
    sourcePaidSuccessorPrefixQueryProgram_typed_of_paperBO P L hBO
      fallback operation default hmalTsev capConstant
      capExponent hexact source hcount hpreserves markers
      hlen rows hrows hframe (List.ofFn tuple) tuple
      hsupported (by simp) cache registry
  have hchosenEq : chosen = tuple := by
    apply List.ofFn_injective
    have htake : (List.ofFn chosen).take
        (List.ofFn tuple).length = List.ofFn chosen := by
      simpa only [List.length_ofFn] using
        (List.take_length (l := List.ofFn chosen))
    calc
      List.ofFn chosen = (List.ofFn chosen).take
          (List.ofFn tuple).length := htake.symm
      _ = List.ofFn tuple := by
        rw [hprinted]
        exact hprefix
  subst chosen
  let selected := registry.registerOfPaperBO P L hBO f
    (originalSplitMarginal_realizable P L base hcount)
    tuple hchosen
  have hanswerCore : answer =
      (some fullRow,
        (selected.1.rows.map List.ofFn,
          (selected.2.val,
            (firstCachedTypeProgram d).run
              (selected.2,
                cache[(List.ofFn tuple).length]?.getD [])))) := by
    dsimp only [answer]
    rw [sourcePaidSuccessorGuardedPrefixQueryProgram_supported
      P L fallback operation default capConstant capExponent
      querySource hsome]
    simpa only [querySource, selected] using hquery
  have hmissCached :
      (firstCachedTypeProgram d).run
        (selected.2,
          cache[(List.ofFn tuple).length]?.getD []) = none := by
    change answer.2.2.2 = none at hmiss
    rw [hanswerCore] at hmiss
    exact hmiss
  have hregistry : answer.2.1 =
      selected.1.rows.map List.ofFn := by
    rw [hanswerCore]
  have hname : answer.2.2.1 = selected.2.val := by
    rw [hanswerCore]
  have hmissResult := publicAdaptiveTerminalCacheMissProgram_exact_of_paperBO
    P L hBO default base hcount (markers, rows) tuple
      hchosen cache registry hcache answer hregistry hname
      hmissCached
  have hresultEq : result =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length, [selected.2]), cache),
          [selected.2])) := by
    dsimp only [result]
    rw [sourcePaidAdaptiveTerminalResultProgram_run]
    have hextension : answer.1.isSome = true := by
      rw [hanswerCore]
      rfl
    simp only [hextension, ite_true]
    rw [sourcePaidAdaptiveTerminalResolveProgram_run,
      sourcePaidAdaptiveQueryResolverSourceProgram_run]
    rw [publicAdaptiveTerminalResolvedQueryProgram_miss
      P L default _ answer hmiss]
    exact hmissResult.1
  have hprefixSelected : registry.rows <+: selected.1.rows :=
    registry.rows_prefix_registerWithRayBound P f _
      tuple hchosen
  have hrowExact : IsExactAdaptiveTypeRow P f selected.1
      (List.ofFn tuple) [selected.2] :=
    adaptiveTerminalType_exact_of_paperBO P L hBO f
      (originalSplitMarginal_realizable P L base hcount)
      registry tuple hchosen
  have hshape : result =
      (selected.1.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length, result.2.2), cache),
          result.2.2)) := by
    rw [hresultEq]
  have hcacheUpdated : IsExactAdaptiveTypeCache P f
      selected.1 result.2.1 := by
    rw [hresultEq]
    have hcacheMiss := hmissResult.2.1
    rw [hmissResult.1] at hcacheMiss
    exact hcacheMiss
  have hrowExactCurrent : IsExactAdaptiveTypeRow P f
      selected.1 (List.ofFn tuple) result.2.2 := by
    rw [hresultEq]
    exact hrowExact
  have hrowNodup : result.2.2.Nodup := by
    rw [hresultEq]
    simp
  exact ⟨selected.1, hshape, hprefixSelected,
    hcacheUpdated, hrowExactCurrent, hrowNodup⟩

/-- The terminal action returns the exact singleton row through the
physical parent stack and stores its exact updated cache. -/
theorem sourcePaidAdaptiveTerminalStepProgram_exact_miss_complete_of_frame_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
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
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (tuple : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L fallback
      operation source tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache)
    (hsome : (prefixExtensionProgram d default operation).run
      ((markers, rows), List.ofFn tuple) ≠ none)
    (hmiss :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), List.ofFn tuple)),
            cache), registry.rows.map List.ofFn)).2.2.2 = none)
    (rest : List (PhysicalTypeStackFrame d)) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount),
      let querySource :=
        (((source, ((markers, rows), List.ofFn tuple)), cache),
          registry.rows.map List.ofFn)
      let answer :=
        (sourcePaidSuccessorGuardedPrefixQueryProgram P L
          fallback operation default capConstant capExponent).run
            querySource
      let terminal :=
        (sourcePaidAdaptiveTerminalResultProgram P L fallback
          operation default).run (querySource, answer)
      let step :=
        (sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (querySource, rest)
      step = (updated.rows.map List.ofFn,
        (((physicalTypeStackReturnProgram d).run
          (rest, terminal.2.2),
          (insertPhysicalTypeProgram d).run
            (((List.ofFn tuple).length, terminal.2.2), cache)),
          terminal.2.2)) ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated step.2.1.2 ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated (List.ofFn tuple) step.2.2 ∧
      step.2.2.Nodup := by
  obtain ⟨updated, hshape, hprefix, hcacheUpdated,
    hrowExact, hrowNodup⟩ :=
    sourcePaidAdaptiveTerminalResultProgram_exact_miss_complete_of_frame_paperBO
      P L hBO fallback operation default hmalTsev
      capConstant capExponent hexact source hcount hpreserves
      markers hlen rows hrows hframe tuple hsupported cache
      registry hcache hsome hmiss
  let querySource :=
    (((source, ((markers, rows), List.ofFn tuple)), cache),
      registry.rows.map List.ofFn)
  let answer :=
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L
      fallback operation default capConstant capExponent).run
        querySource
  let terminal :=
    (sourcePaidAdaptiveTerminalResultProgram P L fallback
      operation default).run (querySource, answer)
  let step :=
    (sourcePaidAdaptiveTerminalStepProgram P L fallback
      operation default capConstant capExponent).run
        (querySource, rest)
  have hstep : step =
      (terminal.1,
        (((physicalTypeStackReturnProgram d).run
          (rest, terminal.2.2), terminal.2.1),
          terminal.2.2)) := by
    exact sourcePaidAdaptiveTerminalStepProgram_run
      P L fallback operation default capConstant capExponent
      querySource rest
  have hstepShape : step =
      (updated.rows.map List.ofFn,
        (((physicalTypeStackReturnProgram d).run
          (rest, terminal.2.2),
          (insertPhysicalTypeProgram d).run
            (((List.ofFn tuple).length, terminal.2.2), cache)),
          terminal.2.2)) := by
    have hregistryEq : terminal.1 =
        updated.rows.map List.ofFn :=
      congrArg Prod.fst hshape
    have hcacheEq : terminal.2.1 =
        (insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length, terminal.2.2), cache) :=
      congrArg (fun value => value.2.1) hshape
    rw [hstep]
    rw [hregistryEq, hcacheEq]
  have hcacheStep : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated step.2.1.2 := by
    rw [hstep]
    exact hcacheUpdated
  have hrowStep : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated (List.ofFn tuple) step.2.2 := by
    rw [hstep]
    exact hrowExact
  have hnodupStep : step.2.2.Nodup := by
    rw [hstep]
    exact hrowNodup
  exact ⟨updated, hstepShape, hprefix, hcacheStep,
    hrowStep, hnodupStep⟩

end SymPlGH.Problem.CaiChen
