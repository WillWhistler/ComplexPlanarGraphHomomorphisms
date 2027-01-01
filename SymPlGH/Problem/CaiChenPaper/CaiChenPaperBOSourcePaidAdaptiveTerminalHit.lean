module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalUnsupported
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveExactCacheQuery

/-!
# Exact source-paid terminal cache hit under paper BO

A supported physical prefix can reuse a completed cache row. The
guarded query may first append a ray to the registry; exactness of
the returned type is preserved across that update.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A source-paid terminal hit returns the exact completed row with
an append-only registry update and no cache insertion. -/
theorem sourcePaidAdaptiveTerminalResultProgram_exact_hit_of_paperBO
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
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (sourcePaidSuccessorPrefixArity P L
      fallback operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L
      fallback operation source target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache)
    (hsome :
      (prefixExtensionProgram d default operation).run
        ((markers, rows), pre) ≠ none)
    (names : List (Fin d))
    (hhit :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount),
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
      output = (updated.rows.map List.ofFn,
        (cache, names)) ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated pre output.2.2 ∧
      output.2.2.Nodup := by
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), pre)), cache),
      registry.rows.map List.ofFn)
  let answer :=
    (sourcePaidSuccessorGuardedPrefixQueryProgram P L
      fallback operation default capConstant capExponent).run
        request
  obtain ⟨updated, hprinted, hprefix,
    hrowExact, hrowNodup⟩ :=
    sourcePaidSuccessorGuardedPrefixQueryProgram_exact_cache_hit_of_paperBO
      P L hBO fallback operation default hmalTsev
      capConstant capExponent hexact source hcount hpreserves
      markers hlen rows hrows hframe pre target
      hsupported hpre cache registry hcache hsome names hhit
  have hextension : ∃ fullRow : List (Fin d),
      answer.1 = some fullRow := by
    cases hfull : (prefixExtensionProgram d default
      operation).run ((markers, rows), pre) with
    | none => exact False.elim (hsome hfull)
    | some fullRow =>
        refine ⟨fullRow, ?_⟩
        change
          ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant capExponent).run
              request).1 = some fullRow
        rw [sourcePaidSuccessorGuardedPrefixQueryProgram_supported
          P L fallback operation default capConstant
            capExponent request hsome]
        rw [sourcePaidSuccessorPrefixQueryProgram_run]
        exact hfull
  obtain ⟨fullRow, hfirst⟩ := hextension
  have hresolved :=
    publicAdaptiveTerminalResolvedQueryProgram_hit
      P L default
      ((sourcePaidAdaptiveQueryResolverSourceProgram P L
        fallback operation).run request)
      answer fullRow names hfirst hhit
  have houtput :
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run (request, answer) =
          (updated.rows.map List.ofFn, (cache, names)) := by
    rw [sourcePaidAdaptiveTerminalResultProgram_run]
    simp only [hfirst, Option.isSome_some, ↓reduceIte]
    rw [sourcePaidAdaptiveTerminalResolveProgram_run,
      hresolved.1]
    rw [sourcePaidAdaptiveQueryResolverSourceProgram_run]
    exact congrArg (fun printed => (printed, (cache, names)))
      hprinted
  refine ⟨updated, houtput, hprefix, ?_, ?_⟩
  · rw [houtput]
    exact hrowExact
  · rw [houtput]
    exact hrowNodup

end SymPlGH.Problem.CaiChen
