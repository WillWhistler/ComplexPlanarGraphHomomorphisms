module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedEnteredPending
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedDepth

/-!
# Certified entered finalization branch

An exhausted entered frame has one exact returned child type per
source scanner value. The saved weighted miss witness makes their
union a new exact cache type. The concrete controller finalizes that
frame, returns its row, and preserves the complete fold invariant.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The concrete entered finalization branch preserves the source-
relative certified fold invariant under the checked Mal'tsev frame
resources. -/
theorem publicAdaptivePhysicalStepProgram_certified_entered_final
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
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed,
            ((frame :: rest, cache), lastRow))))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = []) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run
            ((base, (markers, rows)),
              (printed,
                ((frame :: rest, cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, hfresh,
    haligned, hdepth, hnonterminal, _⟩ :=
    hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  let f := originalSplitMarginal P L base hcount
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hpre : frame.2.1.length <
      originalMarginalPrefixArity P L base :=
    hnonterminal frame (by simp) hentered
  have hroom : ∀ parent tail,
      rest = parent :: tail →
        parent.2.2.2.length < d := by
    intro parent tail hrest
    subst rest
    exact alignedAdaptivePhysicalStack_parent_room
      P f registry nextValues frame parent tail
      haligned
      (physicalPinnedNextValuesProgram_nodup
        d default operation markers rows
        parent.2.1)
  have hfinal :=
    publicAdaptivePhysicalEnteredStepProgram_finalize_certified
      P L default operation hmalTsev base hcount
      hpreserves markers hlen rows hrows hframe
      registry frame rest cache lastRow
      hentered hpending hpre haligned
      hexact.2.1 hexact.2.2 hroom hfresh
  have hdepth' : IsDepthExactPhysicalTypeStack
      ((publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))).2.1.1 := by
    rw [publicAdaptivePhysicalEnteredStepProgram_run,
      physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache lastRow]
    exact physicalTypeStackFinalizeProgram_preserves_depthExact_adaptive
      P f registry nextValues frame rest
      haligned hdepth cache
  have hnonterminal' :
      AreEnteredPhysicalFramesNonterminal
        (originalMarginalPrefixArity P L base)
        ((publicAdaptivePhysicalEnteredStepProgram
          P default).run
            (registry.rows.map List.ofFn,
              ((frame :: rest, cache), lastRow))).2.1.1 := by
    rw [publicAdaptivePhysicalEnteredStepProgram_run,
      physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache lastRow]
    exact physicalTypeStackFinalizeProgram_preserves_nonterminal_adaptive
      (originalMarginalPrefixArity P L base)
      frame rest cache hnonterminal
  have hlast' :
      ((publicAdaptivePhysicalEnteredStepProgram
        P default).run
          (registry.rows.map List.ofFn,
            ((frame :: rest, cache), lastRow))).2.2.Nodup := by
    rw [publicAdaptivePhysicalEnteredStepProgram_run,
      physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache lastRow,
      physicalTypeStackFinalizeProgram_run]
    exact typeUnionProgram_run_nodup d frame.2.2.2
  rw [publicAdaptivePhysicalStepProgram_run_entered
    P L default operation scalar
      (base, (markers, rows))
      (registry.rows.map List.ofFn)
      frame rest cache lastRow hentered]
  exact ⟨rfl, registry, hfinal.1,
    hfinal.2.1, hfinal.2.2.1,
    hdepth', hnonterminal', hlast'⟩

end SymPlGH.Problem.CaiChen
