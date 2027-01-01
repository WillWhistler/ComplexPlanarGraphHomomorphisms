module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedReturn

/-!
# Certified nonterminal no-insertion return

The guarded physical query returns immediately for an unsupported
prefix or an exact partial-cache hit. When the selected row is exact
and duplicate-free, the common weighted child-return theorem proves
the entire source-relative invariant for the concrete controller.
The supported miss follows the separate entered-frame route.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A nonterminal guarded no-insertion answer with an exact returned
row preserves the complete certified fold state. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_return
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
    (lastRow : List (Fin d))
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
    (hnotterminal : frame.2.1.length ≠
      markers.length)
    (full : Option (List (Fin d)))
    (name : ℕ)
    (hit : Option (List (Fin d)))
    (hreturn : full = none ∨ hit.isSome = true)
    (hquery :
      (publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
              cache), old.rows.map List.ofFn) =
          (full,
            (updated.rows.map List.ofFn,
              (name, hit))))
    (hrowExact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated frame.2.1 (hit.getD []))
    (hrowNodup : (hit.getD []).Nodup) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (old.rows.map List.ofFn,
                ((frame :: rest, cache), lastRow)))) := by
  let f := originalSplitMarginal P L base hcount
  let source :=
    (((base, ((markers, rows), frame.2.1)),
      cache), old.rows.map List.ofFn)
  let row := hit.getD []
  have hreturned := certified_adaptive_physical_return
    P f default operation markers rows old updated
      hprefix frame rest cache row
      hexact.2.1 hexact.2.2 hfresh haligned
      hdepth hnonterminal hrowExact hrowNodup
  have hnonterminalRun :
      (publicAdaptivePhysicalNonterminalStepProgram
        P L default operation scalar).run
          (source, (frame :: rest, lastRow)) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            (rest, row), cache), row)) := by
    rw [publicAdaptivePhysicalNonterminalStepProgram_run,
      hquery]
    rcases hreturn with hnone | hhit
    · subst full
      simp [row, source]
    · cases hit with
      | none => cases hhit
      | some names =>
          cases full with
          | none => simp [row, source]
          | some fullRow => simp [row, source]
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame rest
      cache lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hnotterminal, decide_false]
  rw [hnonterminalRun]
  exact ⟨rfl, updated,
    hreturned.1, hreturned.2.1,
    hreturned.2.2.1, hreturned.2.2.2.1,
    hreturned.2.2.2.2.1,
    hreturned.2.2.2.2.2⟩

/-- The physical support test's false branch returns the exact empty
weighted type and preserves the entire certified fold state. The
Mal'tsev-frame hypotheses are the resources used to turn physical
non-extension into semantic non-support. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_unsupported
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
    (hnotterminal : frame.2.1.length ≠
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
  have hunsupported : ∀ tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d,
      (List.ofFn tuple).take frame.2.1.length =
        frame.2.1 →
      nonplanarRowVector
        (originalSplitMarginal P L base hcount)
        tuple = 0 := by
    intro tuple hpre
    by_contra hnonzero
    have hsupport : OriginalMarginalRowSupported
        P L base tuple := by
      change originalMarginalRowValue P L base
        tuple ≠ 0
      rw [originalSplitMarginal_row P L base
        hcount tuple]
      exact hnonzero
    obtain ⟨fullRow, hfullRow⟩ :=
      prefixExtensionProgram_complete
        default operation hmalTsev
        (OriginalMarginalRowSupported P L base)
        hpreserves markers hlen rows hrows
        hframe frame.2.1 tuple hsupport hpre
    rw [← publicAdaptivePhysicalExtensionProgram_run
      P L default operation base (markers, rows)
      frame.2.1 cache
      (registry.rows.map List.ofFn)] at hfullRow
    rw [hnone] at hfullRow
    cases hfullRow
  refine publicAdaptivePhysicalStepProgram_certified_nonterminal_return
    P L default operation scalar base hcount markers rows
    registry registry (List.prefix_refl _)
    frame rest cache lastRow hexact hfresh haligned
    hdepth hnonterminal hflag hnotterminal none 0 none
    (Or.inl rfl) ?_ ?_ (by simp)
  · exact publicAdaptiveGuardedPrefixQueryProgram_unsupported
      P L default operation scalar
        (((base, ((markers, rows), frame.2.1)),
            cache), registry.rows.map List.ofFn)
      hnone
  · exact adaptiveUnsupportedType_exact P
      (originalSplitMarginal P L base hcount)
      registry frame.2.1 hunsupported

end SymPlGH.Problem.CaiChen
