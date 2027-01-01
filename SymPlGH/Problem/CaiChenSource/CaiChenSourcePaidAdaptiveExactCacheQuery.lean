module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPrefixQuery
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactCacheHit

/-!
# Exact cache hits in the source-paid successor query

A physical cache hit after registering a supported successor ray
denotes the complete weighted type of the requested prefix. The
registry can grow during the query without changing any previously
completed cache row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A hit in the physical source-paid cache is an exact adaptive
type row, and the ray registry grows by an append-only update. -/
theorem sourcePaidSuccessorPrefixQueryProgram_exact_cache_hit
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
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
    (names : List (Fin d))
    (hhit :
      ((sourcePaidSuccessorPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount),
      ((sourcePaidSuccessorPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated pre names ∧
      names.Nodup := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  have hprefixLength : pre.length < cache.length := by
    have hle : pre.length ≤
        sourcePaidSuccessorPrefixArity P L fallback operation
          source := by
      have hlength := congrArg List.length hpre
      simp only [List.length_take, List.length_ofFn] at hlength
      omega
    change pre.length ≤ originalMarginalPrefixArity P L
      (source.val.1, source.val.2.length) at hle
    rw [hcache.1]
    omega
  obtain ⟨fullRow, tuple, htuple, hquery,
    hprinted, hfullPre⟩ :=
    sourcePaidSuccessorPrefixQueryProgram_typed
      P L hfinite fallback operation default hmalTsev
      capConstant capExponent hexact source hcount hpreserves
      markers hlen rows hrows hframe pre target
      hsupported hpre cache registry
  let updated := registry.register P L hfinite f
    (originalSplitMarginal_realizable P L base hcount)
    tuple htuple
  have hprefixRegistry : registry.rows <+:
      updated.1.rows :=
    registry.rows_prefix_register P L hfinite f
      (originalSplitMarginal_realizable P L base hcount)
      tuple htuple
  have hcacheUpdated : IsExactAdaptiveTypeCache
      P f updated.1 cache :=
    hcache.of_registry_prefix P f registry
      updated.1 hprefixRegistry cache
  let level : Fin
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) :=
    ⟨pre.length, by
      change pre.length < originalMarginalPrefixArity P L
        (source.val.1, source.val.2.length) + 1
      rw [← hcache.1]
      exact hprefixLength⟩
  have hknown : IsExactAdaptiveTypeLevel P f
      updated.1 pre.length
        (cache[pre.length]?.getD []) := by
    simpa only [level] using
      hcacheUpdated.2 level
  have hselected :
      (firstCachedTypeProgram d).run
        (updated.2,
          cache[pre.length]?.getD []) =
        some names := by
    rw [hquery] at hhit
    simpa only [updated] using hhit
  have htuplePre : (List.ofFn tuple).take
      pre.length = pre := by
    simpa only [hprinted] using hfullPre
  have hexactRow :=
    firstCachedTypeProgram_exact_adaptive_hit
      P L (L.finite_type_structural_certificate
        P hfinite) f
      (originalSplitMarginal_realizable P L base hcount)
      updated.1 pre tuple htuple htuplePre
      updated.2
      (registry.register_index_lt_rows P L
        hfinite f
        (originalSplitMarginal_realizable P L base hcount)
        tuple htuple)
      (registry.register_selected P L hfinite f
        (originalSplitMarginal_realizable P L base hcount)
        tuple htuple)
      (cache[pre.length]?.getD []) hknown
      names hselected
  refine ⟨updated.1, ?_, hprefixRegistry,
    hexactRow.1, hexactRow.2⟩
  rw [hquery]

/-- The guarded physical query has the same exact-cache-hit
property whenever its support-frame extension succeeds. -/
theorem sourcePaidSuccessorGuardedPrefixQueryProgram_exact_cache_hit
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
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
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated pre names ∧
      names.Nodup := by
  have hrun :=
    sourcePaidSuccessorGuardedPrefixQueryProgram_supported
      P L fallback operation default capConstant capExponent
        (((source, ((markers, rows), pre)), cache),
          registry.rows.map List.ofFn) hsome
  rw [hrun] at hhit ⊢
  exact sourcePaidSuccessorPrefixQueryProgram_exact_cache_hit
    P L hfinite fallback operation default hmalTsev
    capConstant capExponent hexact source hcount hpreserves
    markers hlen rows hrows hframe pre target
    hsupported hpre cache registry hcache names hhit

end SymPlGH.Problem.CaiChen
