module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedNonterminalMiss
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCacheHit
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitTerminalMiss

/-!
# Certified physical steps at a fixed split under paper BO

Each branch uses scalar exactness only at the current marginal split.
Paper Block Orthogonality supplies the bounded ray registry and type
partition needed by the physical query.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality a miss produces a fresh frame. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_fresh_frame_of_miss_at_of_paperBO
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
    (hsupported : OriginalMarginalRowSupported
      P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (hframePre : frame.2.1 = pre)
    (hsome :
      (publicAdaptivePhysicalExtensionProgram
        P L default operation).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn) ≠ none)
    (hmiss :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsFreshAdaptiveFrame P
        (originalSplitMarginal P L base hcount)
        updated cache frame := by
  let f := originalSplitMarginal P L base hcount
  have hguard :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar
        (((base, ((markers, rows), pre)), cache),
          registry.rows.map List.ofFn) hsome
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
  have hlookup :
      (firstCachedTypeProgram d).run
        (updated.2,
          cache[frame.2.1.length]?.getD []) = none := by
    rw [hguard, hquery] at hmiss
    simpa only [updated, hframePre] using hmiss
  have htuplePre :
      (List.ofFn tuple).take frame.2.1.length =
        frame.2.1 := by
    rw [hframePre]
    simpa only [hprinted] using hfullPre
  have hfresh : IsFreshAdaptiveFrame P f
      updated.1 cache frame :=
    IsFreshAdaptiveFrame.of_lookup_miss
      P f updated.1 cache frame updated.2
      (registry.registerWithRayBound_index_lt_rows P f _
        tuple htuple)
      tuple htuple htuplePre
      (registry.registerWithRayBound_selected P f _
        tuple htuple)
      hlookup
  refine ⟨updated.1, ?_, ?_, hfresh⟩
  · rw [hguard, hquery]
  · exact registry.rows_prefix_registerWithRayBound P f _
      tuple htuple

/-- Under block orthogonality, the guarded prefix query is exact on a cache hit. -/
theorem publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at_of_paperBO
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
    (hsome :
      (publicAdaptivePhysicalExtensionProgram
        P L default operation).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn) ≠ none)
    (names : List (Fin d))
    (hhit :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
          updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        updated pre names ∧
      names.Nodup := by
  have hrun :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar
        (((base, ((markers, rows), pre)), cache),
          registry.rows.map List.ofFn) hsome
  rw [hrun] at hhit ⊢
  exact adaptiveMarginalPrefixTypeQueryProgram_exact_cache_hit_at_of_paperBO
    P L hBO default operation hmalTsev
      scalar base hcount hscalar hpreserves
      markers hlen rows hrows hframe pre
      target hsupported hpre cache registry
      hcache names hhit

/-- Under block orthogonality, a terminal step with a cache hit stays certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_hit_at_of_paperBO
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length =
      markers.length)
    (names : List (Fin d))
    (hhit :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source ≠ none := by
    intro hnone
    have hfalse :=
      publicAdaptiveGuardedPrefixQueryProgram_unsupported
        P L default operation scalar source hnone
    rw [hfalse] at hhit
    cases hhit
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  obtain ⟨updated, hprinted, hprefix,
    hrowExact, hrowNodup⟩ :=
    publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at_of_paperBO
      P L hBO default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe frame.2.1 target hsupport
      hpre cache registry hexact.2.1 hsome names hhit
  have hguardQuery :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar source hsome
  have hnumericHit :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.2.2 =
          some names := by
    rw [hguardQuery] at hhit
    exact hhit
  have hnumericRegistry :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.1 =
          updated.rows.map List.ofFn := by
    rw [hguardQuery] at hprinted
    exact hprinted
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none => exact False.elim (hsome hphysical)
  | some fullRow =>
      have hprefixRun :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), frame.2.1) =
              some fullRow := by
        change (prefixExtensionProgram d default operation).run
          ((markers, rows), frame.2.1) =
            some fullRow at hphysical
        exact hphysical
      have hextension :
          ((adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source).1 =
              some fullRow := by
        rw [adaptiveMarginalPrefixTypeQueryProgram_run]
        exact hprefixRun
      have hresolver :=
        publicAdaptiveTerminalResolvedQueryProgram_hit
          P L default source
          ((adaptiveMarginalPrefixTypeQueryProgram
            P L default operation scalar).run source)
          fullRow names hextension hnumericHit
      have hresolved :
          (publicAdaptiveTerminalGuardedProgram
            P L default operation scalar).run source =
            (updated.rows.map List.ofFn,
              (cache, names)) := by
        rw [publicAdaptiveTerminalGuardedProgram_run_supported
          P L default operation scalar source hsome,
          hresolver.1]
        exact congrArg
          (fun printed => (printed, (cache, names)))
          hnumericRegistry
      exact publicAdaptivePhysicalStepProgram_certified_terminal_return
        P L default operation scalar base hcount markers rows
        registry updated hprefix frame rest cache lastRow
        names hexact hfresh haligned hdepth hnonterminal
        hflag hterminal hresolved hrowExact hrowNodup

/-- Under block orthogonality, a terminal step with a cache miss stays certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_miss_at_of_paperBO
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length =
      markers.length)
    (hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn) ≠
          none)
    (hmiss :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              none) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  have hpreEq : frame.2.1 = List.ofFn target := by
    have htake :
        (List.ofFn target).take frame.2.1.length =
          List.ofFn target := by
      have heq : frame.2.1.length =
          (List.ofFn target).length := by
        simp [hterminal, hlen]
      rw [heq]
      exact List.take_length
    exact hpre.symm.trans htake
  have hguardQuery :=
    publicAdaptiveGuardedPrefixQueryProgram_supported
      P L default operation scalar source hsome
  have hnumericMiss :
      ((adaptiveMarginalPrefixTypeQueryProgram
        P L default operation scalar).run source).2.2.2 =
          none := by
    rw [hguardQuery] at hmiss
    exact hmiss
  obtain ⟨updated, hshape, hprefix,
    hcacheUpdated, hrowExact, hrowNodup⟩ :=
    publicAdaptiveTerminalResolvedQueryProgram_exact_miss_complete_of_frame_at_paperBO
      P L hBO default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe target hsupport cache
      registry hexact.2.1 (by
        simpa only [source, hpreEq] using hnumericMiss)
  let answer :=
    (adaptiveMarginalPrefixTypeQueryProgram
      P L default operation scalar).run source
  let result :=
    (publicAdaptiveTerminalResolvedQueryProgram
      P L default).run (source, answer)
  let row := result.2.2
  have hshapeCurrent :
      result = (updated.rows.map List.ofFn,
        ((insertPhysicalTypeProgram d).run
          ((frame.2.1.length, row), cache), row)) := by
    simpa only [result, row, answer, source, hpreEq]
      using hshape
  have hcacheInserted : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      updated
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)) := by
    have hcacheCurrent : IsExactAdaptiveTypeCache P
        (originalSplitMarginal P L base hcount)
        updated result.2.1 := by
      simpa only [result, answer, source, hpreEq]
        using hcacheUpdated
    rw [hshapeCurrent] at hcacheCurrent
    exact hcacheCurrent
  have hrowCurrent : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated frame.2.1 row := by
    simpa only [row, result, answer, source, hpreEq]
      using hrowExact
  have hrowNodupCurrent : row.Nodup := by
    simpa only [row, result, answer, source, hpreEq]
      using hrowNodup
  have hresolved :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run source =
        (updated.rows.map List.ofFn,
          ((insertPhysicalTypeProgram d).run
            ((frame.2.1.length, row), cache), row)) := by
    rw [publicAdaptiveTerminalGuardedProgram_run_supported
      P L default operation scalar source hsome]
    exact hshapeCurrent
  exact publicAdaptivePhysicalStepProgram_certified_terminal_miss_of_exact
    P L default operation scalar base hcount markers rows
    registry updated hprefix frame rest cache lastRow row
    hexact hfresh haligned hdepth hnonterminal hflag
    hterminal hresolved hcacheInserted hrowCurrent
    hrowNodupCurrent

/-- Under block orthogonality, a nonterminal step with a cache hit stays certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_hit_at_of_paperBO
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠
      markers.length)
    (names : List (Fin d))
    (hhit :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source ≠ none := by
    intro hnone
    have hfalse :=
      publicAdaptiveGuardedPrefixQueryProgram_unsupported
        P L default operation scalar source hnone
    rw [hfalse] at hhit
    cases hhit
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  obtain ⟨updated, hprinted, hprefix,
    hrowExact, hrowNodup⟩ :=
    publicAdaptiveGuardedPrefixQueryProgram_exact_cache_hit_at_of_paperBO
      P L hBO default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe frame.2.1 target hsupport
      hpre cache registry hexact.2.1 hsome names hhit
  cases hquery : (publicAdaptiveGuardedPrefixQueryProgram
      P L default operation scalar).run source with
  | mk full answer =>
      rcases answer with ⟨printed, name, hit⟩
      have hp : printed = updated.rows.map List.ofFn := by
        change ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.1 =
            updated.rows.map List.ofFn at hprinted
        simpa only [hquery] using hprinted
      have hh : hit = some names := by
        change ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.2.2 =
            some names at hhit
        simpa only [hquery] using hhit
      subst printed
      subst hit
      exact publicAdaptivePhysicalStepProgram_certified_nonterminal_return
        P L default operation scalar base hcount markers rows
        registry updated hprefix frame rest cache lastRow
        hexact hfresh haligned hdepth hnonterminal
        hflag hnotterminal full name (some names)
        (Or.inr (by simp)) hquery hrowExact hrowNodup

/-- Under block orthogonality, a nonterminal step with a cache miss stays certified. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_at_of_paperBO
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hlast : lastRow.Nodup)
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠
      markers.length)
    (hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn) ≠
          none)
    (hmiss :
      ((publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)).2.2.2 =
              none) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hpreLength : frame.2.1.length ≤
      originalMarginalPrefixArity P L base :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  obtain ⟨updated, hprinted, hprefix, htopFresh⟩ :=
    publicAdaptiveGuardedPrefixQueryProgram_fresh_frame_of_miss_at_of_paperBO
      P L hBO default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen rows
      hrows hframe frame.2.1 target hsupport hpre
      cache registry frame rfl hsome hmiss
  cases hphysical : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run source with
  | none => exact False.elim (hsome hphysical)
  | some fullRow =>
      have hprefixRun :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), frame.2.1) =
              some fullRow := by
        change (prefixExtensionProgram d default operation).run
          ((markers, rows), frame.2.1) =
            some fullRow at hphysical
        exact hphysical
      have hfirst :
          ((publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source).1 =
              some fullRow := by
        rw [publicAdaptiveGuardedPrefixQueryProgram_supported
          P L default operation scalar source hsome,
          adaptiveMarginalPrefixTypeQueryProgram_run]
        exact hprefixRun
      let name :=
        ((publicAdaptiveGuardedPrefixQueryProgram
          P L default operation scalar).run source).2.2.1
      have hquery :
          (publicAdaptiveGuardedPrefixQueryProgram
            P L default operation scalar).run source =
            (some fullRow,
              (updated.rows.map List.ofFn, (name, none))) := by
        apply Prod.ext
        · exact hfirst
        · apply Prod.ext
          · exact hprinted
          · apply Prod.ext
            · rfl
            · exact hmiss
      exact publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_of_fresh
        P L default operation scalar base hcount
        markers rows registry updated hprefix frame rest
        cache lastRow fullRow name hexact hfresh haligned
        hdepth hlast hnonterminal hflag hnotterminal
        hlen hquery htopFresh

end SymPlGH.Problem.CaiChen
