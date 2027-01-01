module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitTerminalMissRow
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
/-!
Terminal query resolution on a cache miss: a supported full-prefix terminal miss is resolved
exactly and produces one complete registry entry.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A concrete source-paid terminal query resolution turns every
checked supported cache miss into one exact insertion and one
certified terminal call. No shared-layout machine or recursive
completion client is a premise. -/
theorem publicAdaptiveTerminalResolvedQueryProgram_exact_miss_of_frame_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : SymPlGH.Core.MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported
      P L base tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hmiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      let source :=
        (((base, ((markers, rows),
            List.ofFn tuple)), cache),
          registry.rows.map List.ofFn)
      let answer :=
        (adaptiveMarginalPrefixTypeQueryProgram
          P L default operation scalar).run source
      let result :=
        (publicAdaptiveTerminalResolvedQueryProgram
          P L default).run (source, answer)
      result.1 = updated.rows.map List.ofFn ∧
      IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L base hcount)
        updated result.2.1 ∧
      PhysicalAdaptiveCallTrace d .terminalMiss
        cache result.2.1 ∧
      cache.flatten.length <
        result.2.1.flatten.length ∧
      result.2.1.flatten.length ≤
        (originalMarginalPrefixArity P L base + 1) *
          2 ^ d := by
  obtain ⟨updated, hterminal⟩ :=
    publicAdaptiveTerminalCacheMissProgram_exact_of_frame_at
      P L hfinite default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe tuple
      hsupported cache registry hcache hmiss
  refine ⟨updated, ?_⟩
  dsimp only
  rw [publicAdaptiveTerminalResolvedQueryProgram_miss
    P L default
      (((base, ((markers, rows),
          List.ofFn tuple)), cache),
        registry.rows.map List.ofFn)
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn)) hmiss]
  exact hterminal

/-- A supported full-prefix terminal miss produces one registry
extension, one exact inserted cache, and its exact singleton type
row, all from the same concrete resolver run. -/
theorem publicAdaptiveTerminalResolvedQueryProgram_exact_miss_complete_of_frame_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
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
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported
      P L base tuple)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hcache : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      registry cache)
    (hmiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows),
              List.ofFn tuple)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      let source :=
        (((base, ((markers, rows), List.ofFn tuple)),
          cache), registry.rows.map List.ofFn)
      let answer :=
        (adaptiveMarginalPrefixTypeQueryProgram
          P L default operation scalar).run source
      let result :=
        (publicAdaptiveTerminalResolvedQueryProgram
          P L default).run (source, answer)
      let row := result.2.2
      result = (updated.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          (((List.ofFn tuple).length, row), cache),
          row)) ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L base hcount)
        updated result.2.1 ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        updated (List.ofFn tuple) row ∧
      row.Nodup := by
  let source :=
    (((base, ((markers, rows), List.ofFn tuple)),
      cache), registry.rows.map List.ofFn)
  let answer :=
    (adaptiveMarginalPrefixTypeQueryProgram
      P L default operation scalar).run source
  let result :=
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default).run (source, answer)
  obtain ⟨updatedCache, hprintedCache,
    hcacheUpdated, _, _, _⟩ :=
    publicAdaptiveTerminalResolvedQueryProgram_exact_miss_of_frame_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe tuple hsupported cache
      registry hcache hmiss
  obtain ⟨updatedRow, hprintedRow,
    hprefixRow, hrowExact⟩ :=
    publicAdaptiveTerminalResolvedQueryProgram_exact_miss_row_of_frame_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe tuple hsupported cache
      registry hmiss
  have hrows : updatedCache.rows = updatedRow.rows :=
    (List.map_injective_iff.mpr List.ofFn_injective)
      (hprintedCache.symm.trans hprintedRow)
  have heq : updatedCache = updatedRow := by
    cases updatedCache with
    | mk rowsCache nodupCache actualCache =>
        cases updatedRow with
        | mk rowsRow nodupRow actualRow =>
            cases hrows
            rfl
  have hprefix : registry.rows <+: updatedCache.rows := by
    rw [heq]
    exact hprefixRow
  have hrowExactCache : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updatedCache (List.ofFn tuple) result.2.2 := by
    rw [heq]
    exact hrowExact
  have hresolvedMiss :=
    publicAdaptiveTerminalResolvedQueryProgram_miss
      P L default source answer hmiss
  have hrowFormula : result.2.2 =
      [((boundedLabelProgram d).run
        answer.2.2.1).getD default] := by
    change ((publicAdaptiveTerminalResolvedQueryProgram
      P L default).run (source, answer)).2.2 = _
    rw [hresolvedMiss,
      publicAdaptiveTerminalCacheMissProgram_run]
  have hshape : result = (updatedCache.rows.map List.ofFn,
      ((insertPhysicalTypeProgram d).run
        (((List.ofFn tuple).length, result.2.2), cache),
        result.2.2)) := by
    apply Prod.ext
    · exact hprintedCache
    · apply Prod.ext
      · change ((publicAdaptiveTerminalResolvedQueryProgram
          P L default).run (source, answer)).2.1 = _
        rw [hresolvedMiss,
          publicAdaptiveTerminalCacheMissProgram_run,
          hrowFormula]
      · rfl
  have hrowNodup : result.2.2.Nodup := by
    rw [hrowFormula]
    simp
  exact ⟨updatedCache, hshape, hprefix,
    hcacheUpdated, hrowExactCache, hrowNodup⟩

end SymPlGH.Problem.CaiChen
