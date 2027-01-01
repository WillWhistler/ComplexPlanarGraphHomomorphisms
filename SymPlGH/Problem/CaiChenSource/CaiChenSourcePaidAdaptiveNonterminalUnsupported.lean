module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveNonterminalReturn
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveTerminalUnsupported

/-!
# Unsupported source-paid nonterminal prefix

The support guard skips the weighted query and returns the exact
empty type row through the physical parent stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Physical non-extension preserves the projected certified fold
state without changing the ray registry or type cache. -/
theorem sourcePaidAdaptiveNonterminalStepProgram_certified_unsupported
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
        (sourcePaidAdaptiveNonterminalStepProgram P L fallback
          operation default capConstant capExponent).run
            (request, (frame :: rest, lastRow))) := by
  have hunsupported :=
    sourcePaidAdaptiveTerminalResultProgram_exact_unsupported
      P L fallback operation default hmalTsev
      capConstant capExponent source hcount hpreserves
      markers hlen rows hrows hframe frame.2.1
      cache registry hnone
  have hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      registry frame.2.1 [] := by
    rcases hunsupported with ⟨hshape, hrow⟩
    simpa only [hshape] using hrow
  exact sourcePaidAdaptiveNonterminalStepProgram_certified_return
    P L fallback operation default capConstant capExponent
      source hcount markers rows registry registry
      (List.prefix_refl _) frame rest cache lastRow
      hexact hfresh haligned hdepth hnonterminal
      none 0 none (Or.inl rfl)
      (sourcePaidSuccessorGuardedPrefixQueryProgram_unsupported
        P L fallback operation default capConstant
          capExponent
          (((source, ((markers, rows), frame.2.1)), cache),
            registry.rows.map List.ofFn) hnone)
      hrowExact (by simp)

end SymPlGH.Problem.CaiChen
