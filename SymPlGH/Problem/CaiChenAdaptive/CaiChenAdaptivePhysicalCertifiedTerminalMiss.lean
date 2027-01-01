module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalReturn
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveTerminalCacheMiss
/-!
# Certified terminal insertion

A supported terminal miss inserts one exact weighted type at the
completed top prefix level. The returned row is exact at the updated
registry; the inserted cache is exact, and every entered ancestor's
fresh witness remains valid because its prefix level is lower.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Exactness of the inserted cache and returned terminal row
suffices to preserve the complete certified physical-fold invariant
through the concrete source-carrying controller. -/
theorem publicAdaptivePhysicalStepProgram_certified_terminal_miss_of_exact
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
        (updated.rows.map List.ofFn,
          ((insertPhysicalTypeProgram d).run
            ((frame.2.1.length, row), cache), row)))
    (hcacheUpdated : IsExactAdaptiveTypeCache P
      (originalSplitMarginal P L base hcount)
      updated
      ((insertPhysicalTypeProgram d).run
        ((frame.2.1.length, row), cache)))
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
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  let insertedCache :=
    (insertPhysicalTypeProgram d).run
      ((frame.2.1.length, row), cache)
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  have hreturned := certified_adaptive_physical_return
    P f default operation markers rows old updated
      hprefix frame rest cache row
      hexact.2.1 hexact.2.2 hfresh haligned
      hdepth hnonterminal hrowExact hrowNodup
  have hdescending : ArePhysicalStackPrefixesDescending
      (frame :: rest) :=
    alignedAdaptivePhysicalStackFrom_descending
      P f old nextValues none (frame :: rest)
      haligned
  have hfresh' :=
    publicAdaptivePhysicalTerminalStepProgram_preserves_fresh_on_miss
      P f L default operation scalar source
      old updated hprefix frame rest hfresh
      hdescending row hresolved
  have hterminalRun :
      (publicAdaptivePhysicalTerminalStepProgram
        P L default operation scalar).run
          (source, rest) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            (rest, row), insertedCache), row)) := by
    rw [publicAdaptivePhysicalTerminalStepProgram_run,
      hresolved]
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame rest cache
      lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hterminal, decide_true, ↓reduceIte]
  rw [hterminalRun]
  exact ⟨rfl, updated,
    ⟨rfl, hcacheUpdated, hreturned.1.2.2⟩,
    by simpa only [hterminalRun] using hfresh',
    hreturned.2.2.1,
    hreturned.2.2.2.1,
    hreturned.2.2.2.2.1,
    hrowNodup⟩

end SymPlGH.Problem.CaiChen
