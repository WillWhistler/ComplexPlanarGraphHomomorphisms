module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalReturn
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalMiss

/-!
# Certified source-paid nonterminal miss with a fresh ray witness

The physical guarded query updates the actual ray registry and
enters one frame. A fresh ray witness at the missed cache level
certifies the new entered frame; all prior weighted stack and cache
invariants transport through append-only registry growth.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- A supported source-paid query miss with a fresh ray witness
preserves the certified physical-fold invariant after entering the
nonterminal frame. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_miss_of_fresh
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
    (lastRow fullRow : List (Fin d))
    (name : ℕ)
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
        (physicalPinnedNextValuesProgram d default operation).run
          ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack (frame :: rest))
    (hlast : lastRow.Nodup)
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hquery :
      (sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            old.rows.map List.ofFn) =
        (some fullRow,
          (updated.rows.map List.ofFn, (name, none))))
    (htopFresh : IsFreshAdaptiveFrame P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated cache frame) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        old.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
        ((base, (markers, rows)),
          (sourcePaidAdaptiveNonterminalStepProgram P L fallback
            operation default capConstant capExponent).run
              (request, (frame :: rest, lastRow))) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let f := originalSplitMarginal P L base hcount
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram d default operation).run
        ((markers, rows), pre)
  let scanned := nextValues frame.2.1
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  let enteredStack :=
    (physicalTypeStackEnterFromFrameProgram d default
      operation).run ((markers, rows), frame :: rest)
  have hcacheUpdated : IsExactAdaptiveTypeCache P f updated
      cache :=
    hexact.2.1.of_registry_prefix P f old updated
      hprefix cache
  have hstack' : IsBoundedPhysicalTypeStack d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) enteredStack :=
    physicalTypeStackEnterFromFrameProgram_preserves_bounded
      d (sourcePaidSuccessorPrefixArity P L fallback operation
        source) default operation markers rows (frame :: rest)
      hexact.2.2
  have hfresh' : AreEnteredAdaptiveFramesFresh P f updated
      cache enteredStack := by
    have hprior := hfresh.of_registry_prefix P f old updated
      hprefix cache (frame :: rest)
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run] using
      hprior.of_enter P f updated cache frame rest
        htopFresh scanned
  have halignedUpdated : IsAlignedAdaptivePhysicalStack P f
      updated nextValues (frame :: rest) :=
    haligned.of_registry_prefix P f old updated
      hprefix nextValues none (frame :: rest)
  have haligned' : IsAlignedAdaptivePhysicalStack P f
      updated nextValues enteredStack := by
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run] using
      physicalTypeStackEnterProgram_preserves_adaptive_alignment
        P f updated nextValues frame rest halignedUpdated
        scanned rfl
  have hdepth' : IsDepthExactPhysicalTypeStack enteredStack := by
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run] using
      physicalTypeStackEnterProgram_preserves_depthExact
        (frame :: rest) scanned hdepth
  have hlt : frame.2.1.length <
      sourcePaidSuccessorPrefixArity P L fallback operation
        source := by
    have hle := (hexact.2.2.2 frame (by simp)).1
    have hlen' : markers.length =
        originalMarginalPrefixArity P L
          (source.val.1, source.val.2.length) := hlen
    omega
  have hnonterminal' : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) enteredStack := by
    have htail : AreEnteredPhysicalFramesNonterminal
        (sourcePaidSuccessorPrefixArity P L fallback operation
          source) rest := by
      intro current hcurrent hentered
      exact hnonterminal current (by simp [hcurrent]) hentered
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run] using
      physicalTypeStackEnterProgram_preserves_nonterminal
        frame rest htail hlt scanned
  have hnonterminalRun :
      (sourcePaidAdaptiveNonterminalStepProgram P L fallback
        operation default capConstant capExponent).run
          (request, (frame :: rest, lastRow)) =
        (updated.rows.map List.ofFn,
          ((enteredStack, cache), lastRow)) := by
    rw [sourcePaidAdaptiveNonterminalStepProgram_run_branches,
      hquery]
    simp [request, enteredStack]
  dsimp only
  rw [hnonterminalRun]
  exact ⟨rfl, updated,
    ⟨rfl, hcacheUpdated, hstack'⟩,
    hfresh', haligned', hdepth', hnonterminal', hlast⟩

/-- A supported guarded miss supplies the fresh ray witness for
the selected unentered frame, together with an append-only registry
update. -/
theorem sourcePaidSuccessorGuardedPrefixQueryProgram_fresh_frame_of_miss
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
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length =
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source) (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L fallback
      operation source target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (frame : PhysicalTypeStackFrame d)
    (hframePre : frame.2.1 = pre)
    (hsome : (prefixExtensionProgram d default operation).run
      ((markers, rows), pre) ≠ none)
    (hmiss :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    ∃ updated : ActualMarginalRayRegistry P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount),
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), pre)), cache),
            registry.rows.map List.ofFn)).2.1 =
        updated.rows.map List.ofFn ∧
      registry.rows <+: updated.rows ∧
      IsFreshAdaptiveFrame P
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        updated cache frame := by
  let querySource :=
    (((source, ((markers, rows), pre)), cache),
      registry.rows.map List.ofFn)
  let f := originalSplitMarginal P L
    (source.val.1, source.val.2.length) hcount
  have hguard := sourcePaidSuccessorGuardedPrefixQueryProgram_supported
    P L fallback operation default capConstant capExponent
    querySource hsome
  obtain ⟨fullRow, tuple, htuple, hquery,
    hprinted, hfullPre⟩ :=
    sourcePaidSuccessorPrefixQueryProgram_typed P L hfinite
      fallback operation default hmalTsev capConstant
      capExponent hexact source hcount hpreserves markers
      hlen rows hrows hframe pre target hsupported hpre
      cache registry
  let updated := registry.register P L hfinite f
    (originalSplitMarginal_realizable P L
      (source.val.1, source.val.2.length) hcount)
      tuple htuple
  have hlookup : (firstCachedTypeProgram d).run
      (updated.2, cache[frame.2.1.length]?.getD []) =
        none := by
    rw [hguard, hquery] at hmiss
    simpa only [updated, hframePre] using hmiss
  have htuplePre : (List.ofFn tuple).take frame.2.1.length =
      frame.2.1 := by
    rw [hframePre]
    simpa only [hprinted] using hfullPre
  have hfresh : IsFreshAdaptiveFrame P f updated.1 cache
      frame :=
    IsFreshAdaptiveFrame.of_lookup_miss P f updated.1 cache
      frame updated.2
      (registry.register_index_lt_rows P L hfinite f
        (originalSplitMarginal_realizable P L
          (source.val.1, source.val.2.length) hcount)
        tuple htuple)
      tuple htuple htuplePre
      (registry.register_selected P L hfinite f
        (originalSplitMarginal_realizable P L
          (source.val.1, source.val.2.length) hcount)
        tuple htuple)
      hlookup
  refine ⟨updated.1, ?_, ?_, hfresh⟩
  · rw [hguard, hquery]
  · exact registry.rows_prefix_register P L hfinite f
      (originalSplitMarginal_realizable P L
        (source.val.1, source.val.2.length) hcount)
      tuple htuple

/-- A supported source-paid nonterminal cache miss enters one fresh
frame and preserves the certified weighted adaptive state. The
registry update and freshness witness come from the actual guarded
query, with no scalar program selected by stack depth. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_miss
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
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
        source) (fun tuple => List.ofFn tuple ∈ rows))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry (registry.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry
      (fun pre =>
        (physicalPinnedNextValuesProgram d default operation).run
          ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (hlast : lastRow.Nodup)
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (hsome : (prefixExtensionProgram d default operation).run
      ((markers, rows), frame.2.1) ≠ none)
    (hmiss :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L fallback
        operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn)).2.2.2 = none) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        registry.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
        ((base, (markers, rows)),
          (sourcePaidAdaptiveNonterminalStepProgram P L fallback
            operation default capConstant capExponent).run
              (request, (frame :: rest, lastRow))) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hpreLength : frame.2.1.length ≤
      sourcePaidSuccessorPrefixArity P L fallback operation
        source := (hexact.2.2.2 frame (by simp)).1
  have hsomeOld :
      (publicAdaptivePhysicalExtensionProgram P L default
        operation).run
          (((base, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn) ≠ none := by
    simpa only [publicAdaptivePhysicalExtensionProgram_run]
      using hsome
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn) hsomeOld
  obtain ⟨updated, hprinted, hprefix, htopFresh⟩ :=
    sourcePaidSuccessorGuardedPrefixQueryProgram_fresh_frame_of_miss
      P L hfinite fallback operation default hmalTsev
      capConstant capExponent hexactRow source hcount
      hpreserves markers hlen rows hrows hframe
      frame.2.1 target hsupport hpre cache registry frame
      rfl hsome hmiss
  cases hphysical : (prefixExtensionProgram d default
      operation).run ((markers, rows), frame.2.1) with
  | none => exact False.elim (hsome hphysical)
  | some fullRow =>
      have hfirst :
          ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant
              capExponent).run request).1 = some fullRow := by
        rw [sourcePaidSuccessorGuardedPrefixQueryProgram_supported
          P L fallback operation default capConstant
          capExponent request hsome,
          sourcePaidSuccessorPrefixQueryProgram_run]
        exact hphysical
      let name :=
        ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
          fallback operation default capConstant
            capExponent).run request).2.2.1
      have hquery :
          (sourcePaidSuccessorGuardedPrefixQueryProgram P L
            fallback operation default capConstant
              capExponent).run request =
            (some fullRow,
              (updated.rows.map List.ofFn, (name, none))) := by
        apply Prod.ext
        · exact hfirst
        · apply Prod.ext
          · exact hprinted
          · apply Prod.ext
            · rfl
            · exact hmiss
      exact sourcePaidAdaptiveNonterminalStepProgram_certified_miss_of_fresh
        P L fallback operation default capConstant capExponent
        source hcount markers rows registry updated hprefix
        frame rest cache lastRow fullRow name hexact hfresh
        haligned hdepth hlast hnonterminal hnotterminal hlen
        hquery htopFresh

end SymPlGH.Problem.CaiChen
