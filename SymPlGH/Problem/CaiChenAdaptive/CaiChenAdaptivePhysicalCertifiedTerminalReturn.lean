module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalMiss
/-!
# Certified terminal no-insertion return

An unsupported terminal prefix or a supported exact-cache hit
returns one exact weighted type without adding a cache entry. The
common return theorem handles registry growth and parent alignment.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A concrete terminal resolver that preserves the cache and
returns an exact duplicate-free row preserves the full certified
fold state. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_return
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (hprefix : old.rows <+: updated.rows)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hexact : IsExactAdaptivePhysicalSearchState P
      (originalSplitMarginal P L base hcount)
      old (old.rows.map List.ofFn,
        ((frame :: rest, cache), lastRow)))
    (hfresh : AreEnteredAdaptiveFramesFresh P
      (originalSplitMarginal P L base hcount)
      old cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack P
      (originalSplitMarginal P L base hcount)
      old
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
    (hresolved :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), old.rows.map List.ofFn) =
        (updated.rows.map List.ofFn, (cache, row)))
    (hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated frame.2.1 row)
    (hrowNodup : row.Nodup) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (old.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let f := originalSplitMarginal P L base hcount
  have hreturned := certified_adaptive_physical_return
    P f default operation markers rows old updated
      hprefix frame rest cache row
      hexact.2.1 hexact.2.2 hfresh haligned
      hdepth hnonterminal hrowExact hrowNodup
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  have hterminalRun :
      (publicAdaptivePhysicalTerminalStepProgram
        P L default operation scalar).run
          (source, rest) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            (rest, row), cache), row)) := by
    rw [publicAdaptivePhysicalTerminalStepProgram_run,
      hresolved]
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame rest cache
      lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hterminal, decide_true]
  rw [hterminalRun]
  exact ⟨rfl, updated,
    hreturned.1, hreturned.2.1,
    hreturned.2.2.1, hreturned.2.2.2.1,
    hreturned.2.2.2.2.1,
    hreturned.2.2.2.2.2⟩

/-- An unsupported terminal prefix returns the exact empty type
through the lazy physical guard, preserving the certified state. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_unsupported
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (hnone : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn) =
          none) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (registry.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  have hprefix :
      (prefixExtensionProgram d default operation).run
        ((markers, rows), frame.2.1) = none := by
    change (prefixExtensionProgram d default operation).run
      ((markers, rows), frame.2.1) = none at hnone
    exact hnone
  have hresolved :=
    publicAdaptiveTerminalGuardedProgram_exact_unsupported
      P L default operation hmalTsev scalar
      base hcount hpreserves markers hlen rows
      hrows hframe frame.2.1 cache registry hprefix
  exact publicAdaptivePhysicalStepProgram_certified_terminal_return
    P L default operation scalar base hcount markers rows
    registry registry (List.prefix_refl _) frame rest
    cache lastRow [] hexact hfresh haligned hdepth
    hnonterminal hflag hterminal hresolved.1
    (by simpa only [hresolved.1] using hresolved.2)
    (by simp)

end SymPlGH.Problem.CaiChen
