module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalCertifiedReturn
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalHit

/-!
# Source-paid terminal certified branches

The unsupported and cache-hit branches return an exact row without
changing the physical type cache. The supported cache miss has a
separate insertion theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A physically unsupported terminal prefix returns the exact empty
type and preserves the projected certified fold state. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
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
        (physicalPinnedNextValuesProgram d default
          operation).run ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (hnone : (prefixExtensionProgram d default operation).run
      ((markers, rows), frame.2.1) = none) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        registry.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
      ((base, (markers, rows)),
        (sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)) := by
  have hresult :=
    sourcePaidAdaptiveTerminalResultProgram_exact_unsupported
      P L fallback operation default hmalTsev
      capConstant capExponent source hcount hpreserves
      markers hlen rows hrows hframe frame.2.1
      cache registry hnone
  have hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry frame.2.1 [] := by
    rcases hresult with ⟨hshape, hrow⟩
    simpa only [hshape] using hrow
  exact sourcePaidAdaptiveTerminalStepProgram_certified_return
    P L fallback operation default capConstant capExponent
      source hcount markers rows registry registry
      (List.prefix_refl _) frame rest cache lastRow []
      hexact hfresh haligned hdepth hnonterminal
      hresult.1 hrowExact (by simp)

/-- A supported exact terminal cache hit returns a complete type
row and preserves the projected certified fold state. -/
theorem sourcePaidAdaptiveTerminalStepProgram_certified_hit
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
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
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
        (physicalPinnedNextValuesProgram d default
          operation).run ((markers, rows), pre))
      (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source) (frame :: rest))
    (names : List (Fin d))
    (hhit :
      ((sourcePaidSuccessorGuardedPrefixQueryProgram P L
        fallback operation default capConstant capExponent).run
          (((source, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn)).2.2.2 =
              some names) :
    let base : CheckedRawCSP L × ℕ :=
      (source.val.1, source.val.2.length)
    let request : SourcePaidAdaptiveQuerySource P L fallback
        operation :=
      (((source, ((markers, rows), frame.2.1)), cache),
        registry.rows.map List.ofFn)
    IsCertifiedAdaptivePhysicalFoldState P L base hcount
      markers rows default operation
      ((base, (markers, rows)),
        (sourcePaidAdaptiveTerminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, rest)) := by
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let request : SourcePaidAdaptiveQuerySource P L fallback
      operation :=
    (((source, ((markers, rows), frame.2.1)), cache),
      registry.rows.map List.ofFn)
  have hsome : (prefixExtensionProgram d default
      operation).run ((markers, rows), frame.2.1) ≠ none := by
    intro hnone
    have hfalse :=
      sourcePaidSuccessorGuardedPrefixQueryProgram_unsupported
        P L fallback operation default capConstant
          capExponent request hnone
    rw [hfalse] at hhit
    cases hhit
  have hpreLength : frame.2.1.length ≤
      sourcePaidSuccessorPrefixArity P L fallback operation
        source :=
    (hexact.2.2.2 frame (by simp)).1
  obtain ⟨target, hsupport, hpre⟩ :=
    publicAdaptivePhysicalExtensionProgram_supported_target
      P L default operation hmalTsev base hpreserves
      markers hlen rows hrows hframe frame.2.1
      hpreLength cache (registry.rows.map List.ofFn)
      hsome
  obtain ⟨updated, hshape, hprefix,
    hrowExact, hrowNodup⟩ :=
    sourcePaidAdaptiveTerminalResultProgram_exact_hit
      P L hfinite fallback operation default hmalTsev
      capConstant capExponent hexactRow source hcount
      hpreserves markers hlen rows hrows hframe
      frame.2.1 target hsupport hpre cache registry
      hexact.2.1 hsome names hhit
  have hresult :
      (sourcePaidAdaptiveTerminalResultProgram P L fallback
        operation default).run
          (request,
            (sourcePaidSuccessorGuardedPrefixQueryProgram P L
              fallback operation default capConstant
              capExponent).run request) =
        (updated.rows.map List.ofFn, (cache, names)) :=
    hshape
  have hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      updated frame.2.1 names := by
    simpa only [hshape] using hrowExact
  have hnamesNodup : names.Nodup := by
    simpa only [hshape] using hrowNodup
  exact sourcePaidAdaptiveTerminalStepProgram_certified_return
    P L fallback operation default capConstant capExponent
      source hcount markers rows registry updated hprefix
      frame rest cache lastRow names hexact hfresh haligned
      hdepth hnonterminal hresult hrow hnamesNodup

end SymPlGH.Problem.CaiChen
