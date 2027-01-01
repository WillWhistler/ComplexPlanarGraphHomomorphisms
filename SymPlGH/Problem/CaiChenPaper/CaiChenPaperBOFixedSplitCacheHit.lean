module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCacheHit
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitQuery
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOAdaptiveExactCacheHit

/-!
# Split-local exact cache hits under paper BO

At a fixed marginal split, the physical query uses only that split's
scalar coordinates. Paper BO supplies the registry ray bound and
Type Partition, so a hit in an exact partial cache returns the
complete weighted type without a finite-frame certificate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the prefix type query is exact on a cache hit. -/
theorem adaptiveMarginalPrefixTypeQueryProgram_exact_cache_hit_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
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
    (pre : List (Fin d))
    (target : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (names : List (Fin d))
    (hhit :
      ((adaptiveMarginalPrefixTypeQueryProgram P L
        default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      ((adaptiveMarginalPrefixTypeQueryProgram P L
        default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        updated pre names ∧
      names.Nodup := by
  let f := originalSplitMarginal P L base hcount
  have hprefixLength : pre.length < cache.length := by
    have hle : pre.length ≤
        originalMarginalPrefixArity P L base := by
      have hlength := congrArg List.length hpre
      simp only [List.length_take,
        List.length_ofFn] at hlength
      omega
    rw [hcache.1]
    omega
  obtain ⟨fullRow, tuple, htuple, hquery,
    hprinted, hfullPre⟩ :=
    adaptiveMarginalPrefixTypeQueryProgram_typedAt_of_paperBO
      P L hBO default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe pre target
      hsupported hpre cache registry
  let updated := registry.registerOfPaperBO P L hBO f
    (originalSplitMarginal_realizable P L base hcount)
    tuple htuple
  have hprefixRegistry : registry.rows <+:
      updated.1.rows :=
    registry.rows_prefix_registerWithRayBound P f _
      tuple htuple
  have hcacheUpdated : IsExactAdaptiveTypeCache
      P f updated.1 cache :=
    hcache.of_registry_prefix P f registry
      updated.1 hprefixRegistry cache
  let level : Fin
      (originalMarginalPrefixArity P L base + 1) :=
    ⟨pre.length, by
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
  have hexact :=
    firstCachedTypeProgram_exact_adaptive_hit_of_paperBO
      P L hBO f
      (originalSplitMarginal_realizable P L base hcount)
      updated.1 pre tuple htuple htuplePre
      updated.2
      (registry.registerWithRayBound_index_lt_rows
        P f _
        tuple htuple)
      (registry.registerWithRayBound_selected P f _
        tuple htuple)
      (cache[pre.length]?.getD []) hknown
      names hselected
  refine ⟨updated.1, ?_, hprefixRegistry,
    hexact.1, hexact.2⟩
  rw [hquery]


end SymPlGH.Problem.CaiChen
