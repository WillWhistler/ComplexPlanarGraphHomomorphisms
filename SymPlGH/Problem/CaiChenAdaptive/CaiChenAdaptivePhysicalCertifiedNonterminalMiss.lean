module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalHit

/-!
# Certified nonterminal cache miss

The guarded supported miss enters one physical frame. Its weighted
registry can grow, but all earlier completed cache rows and entered
miss witnesses remain valid. The new miss witness is supplied by the
checked physical and numeric query theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A guarded supported miss with a fresh weighted-ray witness
preserves the source-relative certified fold invariant on the
concrete nonterminal controller branch. -/
theorem publicAdaptivePhysicalStepProgram_certified_nonterminal_miss_of_fresh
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
    (lastRow fullRow : List (Fin d))
    (name : ℕ)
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
    (hlast : lastRow.Nodup)
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      (originalMarginalPrefixArity P L base)
      (frame :: rest))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠
      markers.length)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (hquery :
      (publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), old.rows.map List.ofFn) =
        (some fullRow,
          (updated.rows.map List.ofFn,
            (name, none))))
    (htopFresh : IsFreshAdaptiveFrame P
      (originalSplitMarginal P L base hcount)
      updated cache frame) :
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
  let scanned := nextValues frame.2.1
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  let enteredStack :=
    (physicalTypeStackEnterFromFrameProgram
      d default operation).run
        ((markers, rows), frame :: rest)
  have hcacheUpdated : IsExactAdaptiveTypeCache P f
      updated cache :=
    hexact.2.1.of_registry_prefix P f old updated
      hprefix cache
  have hstack' : IsBoundedPhysicalTypeStack d
      (originalMarginalPrefixArity P L base)
      enteredStack :=
    physicalTypeStackEnterFromFrameProgram_preserves_bounded
      d (originalMarginalPrefixArity P L base)
      default operation markers rows (frame :: rest)
      hexact.2.2
  have hfresh' : AreEnteredAdaptiveFramesFresh
      P f updated cache enteredStack := by
    have hprior := hfresh.of_registry_prefix
      P f old updated hprefix cache (frame :: rest)
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
      using hprior.of_enter P f updated cache
        frame rest htopFresh scanned
  have halignedUpdated : IsAlignedAdaptivePhysicalStack
      P f updated nextValues (frame :: rest) :=
    haligned.of_registry_prefix P f old updated
      hprefix nextValues none (frame :: rest)
  have haligned' : IsAlignedAdaptivePhysicalStack
      P f updated nextValues enteredStack := by
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
      using physicalTypeStackEnterProgram_preserves_adaptive_alignment
        P f updated nextValues frame rest
        halignedUpdated scanned rfl
  have hdepth' : IsDepthExactPhysicalTypeStack
      enteredStack := by
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
      using physicalTypeStackEnterProgram_preserves_depthExact
        (frame :: rest) scanned hdepth
  have hlt : frame.2.1.length <
      originalMarginalPrefixArity P L base := by
    have hle := (hexact.2.2.2 frame (by simp)).1
    omega
  have hnonterminal' :
      AreEnteredPhysicalFramesNonterminal
        (originalMarginalPrefixArity P L base)
        enteredStack := by
    have htail : AreEnteredPhysicalFramesNonterminal
        (originalMarginalPrefixArity P L base)
        rest := by
      intro current hcurrent hentered
      exact hnonterminal current (by simp [hcurrent])
        hentered
    simpa only [enteredStack,
      physicalTypeStackEnterFromFrameProgram_run,
      physicalTypeStackEnterProgram_run]
      using physicalTypeStackEnterProgram_preserves_nonterminal
        frame rest htail hlt scanned
  have hnonterminalRun :
      (publicAdaptivePhysicalNonterminalStepProgram
        P L default operation scalar).run
          (source, (frame :: rest, lastRow)) =
        (updated.rows.map List.ofFn,
          ((enteredStack, cache), lastRow)) := by
    rw [publicAdaptivePhysicalNonterminalStepProgram_run,
      hquery]
    rfl
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame rest
      cache lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hnotterminal, decide_false]
  rw [hnonterminalRun]
  exact ⟨rfl, updated,
    ⟨rfl, hcacheUpdated, hstack'⟩,
    hfresh', haligned', hdepth',
    hnonterminal', hlast⟩

end SymPlGH.Problem.CaiChen
