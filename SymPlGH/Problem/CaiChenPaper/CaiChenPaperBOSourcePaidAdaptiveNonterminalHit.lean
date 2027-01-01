module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalUnsupported
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalHit
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveExactCacheQuery

/-!
# Source-paid nonterminal exact cache hit under paper BO

The guarded successor query registers one supported ray and finds a
complete type row in the exact partial cache. The physical resolver
returns that row to the parent without inserting another row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- An exact nonterminal cache hit preserves the projected certified
physical-fold state. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_hit_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
        (sourcePaidAdaptiveNonterminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, (frame :: rest, lastRow))) := by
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
  obtain ⟨updated, hprinted, hprefix,
    hrowExact, hrowNodup⟩ :=
    sourcePaidSuccessorGuardedPrefixQueryProgram_exact_cache_hit_of_paperBO
      P L hBO fallback operation default hmalTsev
      capConstant capExponent hexactRow source hcount
      hpreserves markers hlen rows hrows hframe
      frame.2.1 target hsupport hpre cache registry
      hexact.2.1 hsome names hhit
  cases hquery : (sourcePaidSuccessorGuardedPrefixQueryProgram
      P L fallback operation default capConstant
        capExponent).run request with
  | mk full answer =>
      rcases answer with ⟨printed, name, hit⟩
      have hp : printed = updated.rows.map List.ofFn := by
        change ((sourcePaidSuccessorGuardedPrefixQueryProgram
          P L fallback operation default capConstant
            capExponent).run request).2.1 =
              updated.rows.map List.ofFn at hprinted
        simpa only [hquery] using hprinted
      have hh : hit = some names := by
        change ((sourcePaidSuccessorGuardedPrefixQueryProgram
          P L fallback operation default capConstant
            capExponent).run request).2.2.2 =
              some names at hhit
        simpa only [hquery] using hhit
      subst printed
      subst hit
      exact sourcePaidAdaptiveNonterminalStepProgram_certified_return
        P L fallback operation default capConstant capExponent
        source hcount markers rows registry updated hprefix
        frame rest cache lastRow hexact hfresh haligned
        hdepth hnonterminal full name (some names)
        (Or.inr (by simp)) hquery hrowExact hrowNodup

end SymPlGH.Problem.CaiChen
