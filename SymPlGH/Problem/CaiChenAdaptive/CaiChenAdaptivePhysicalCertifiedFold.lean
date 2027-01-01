module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFullSourceCap
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedFinalize
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalWeightedReturns
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackNonterminal
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCapacity

/-!
# One source-relative invariant for the adaptive physical fold

The copied public source stays fixed. The mutable state carries an
actual append-only ray registry, exact completed cache rows, a
bounded stack, fresh entered misses, weighted child-row alignment,
and a duplicate-free last row. The source-built bit cap follows
from these structural facts. Local preservation by the controller
is a separate branch proof obligation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A complete semantic invariant for one public original-language
marginal during the source-carrying physical fold. -/
def IsCertifiedAdaptivePhysicalFoldState
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : PublicAdaptivePhysicalFullState P L) :
    Prop :=
  state.1 = (base, (markers, rows)) ∧
    ∃ registry : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      IsExactAdaptivePhysicalSearchState P
        (originalSplitMarginal P L base hcount)
        registry state.2 ∧
      AreEnteredAdaptiveFramesFresh P
        (originalSplitMarginal P L base hcount)
        registry state.2.2.1.2 state.2.2.1.1 ∧
      IsAlignedAdaptivePhysicalStack P
        (originalSplitMarginal P L base hcount)
        registry
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        state.2.2.1.1 ∧
      IsDepthExactPhysicalTypeStack
        state.2.2.1.1 ∧
      AreEnteredPhysicalFramesNonterminal
        (originalMarginalPrefixArity P L base)
        state.2.2.1.1 ∧
      state.2.2.2.Nodup

/-- The source-built root starts with an empty actual registry and
exact empty partial cache. Its root frame is unentered and aligned. -/
theorem publicAdaptivePhysicalInitialStateProgram_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
      ((publicAdaptivePhysicalInitialStateProgram
        P L).run (base, (markers, rows))) := by
  rw [publicAdaptivePhysicalInitialStateProgram_run]
  refine ⟨rfl,
    ActualMarginalRayRegistry.empty P
      (originalSplitMarginal P L base hcount),
    ?_, ?_, ?_, ?_, ?_, by simp⟩
  · by_cases hrows : rows.head?.isSome
    · simp only [hrows, ↓reduceIte]
      rw [hlen]
      exact adaptivePhysicalSearchState_root
        P (originalSplitMarginal P L base hcount)
    · simp only [hrows, Bool.false_eq_true,
        ↓reduceIte]
      rw [hlen]
      exact ⟨rfl,
        emptyPhysicalTypeCache_exactAdaptive
          P (originalSplitMarginal P L base hcount)
          (ActualMarginalRayRegistry.empty P
            (originalSplitMarginal P L base hcount)),
        by simp [IsBoundedPhysicalTypeStack]⟩
  · intro frame hframe hentered
    by_cases hrows : rows.head?.isSome
    · simp only [hrows, ↓reduceIte] at hframe
      have heq : frame = physicalTypeRootFrame d := by
        simpa using hframe
      subst frame
      simp [physicalTypeRootFrame] at hentered
    · simp [hrows] at hframe
  · by_cases hrows : rows.head?.isSome
    · simpa [hrows] using
        physicalTypeRootFrame_alignedAdaptive
          P (originalSplitMarginal P L base hcount)
          (ActualMarginalRayRegistry.empty P
            (originalSplitMarginal P L base hcount))
          (fun pre =>
            (physicalPinnedNextValuesProgram
              d default operation).run
                ((markers, rows), pre))
    · simp [hrows, IsAlignedAdaptivePhysicalStack,
        IsAlignedAdaptivePhysicalStackFrom]
  · by_cases hrows : rows.head?.isSome
    · simpa [hrows] using
        physicalTypeRootFrame_depthExact d
    · simp [hrows, IsDepthExactPhysicalTypeStack]
  · intro frame hframe hentered
    by_cases hrows : rows.head?.isSome
    · simp only [hrows, ↓reduceIte] at hframe
      have heq : frame = physicalTypeRootFrame d := by
        simpa using hframe
      subst frame
      simp [physicalTypeRootFrame] at hentered
    · simp [hrows] at hframe

/-- Local preservation of the combined semantic invariant implies
that every actual controller prefix remains certified. This lemma
does not infer local preservation from a partial cache lookup. -/
theorem publicAdaptivePhysicalStepClientProgram_certified_prefix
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
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hstep : ∀ state :
      PublicAdaptivePhysicalFullState P L,
      IsCertifiedAdaptivePhysicalFoldState
        P L base hcount markers rows default
          operation state →
      IsCertifiedAdaptivePhysicalFoldState
        P L base hcount markers rows default
          operation
        ((publicAdaptivePhysicalStepProgram
          P L default operation scalar).run state))
    (consumed : List Unit) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
      (stateAfter
        (publicAdaptivePhysicalStepClientProgram
          P L default operation scalar).run
        ((publicAdaptivePhysicalInitialStateProgram
          P L).run (base, (markers, rows)))
        consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil] using
        publicAdaptivePhysicalInitialStateProgram_certified
          P L base hcount markers hlen rows
            default operation
  | append_singleton consumed0 marker ih =>
      rw [stateAfter_append_singleton,
        publicAdaptivePhysicalStepClientProgram_run]
      exact hstep _ ih

/-- The complete source first prints its polynomial unary cap, then
runs the capped physical fold. No cap is supplied with the
instance. The reset value handles malformed or over-cap runs. -/
noncomputable def publicAdaptivePhysicalSourceCappedFoldProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      (ℕ × PublicAdaptivePhysicalFullState P L)
      (prodBitEncoding
        (prodBitEncoding
          (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (physicalTypeSearchSourceEncoding d))
      (cappedThreadStateEncoding
        (publicAdaptivePhysicalFullStateEncoding
          P L)) := by
  let Source := prodBitEncoding
    (prodBitEncoding
      (checkedRawCSPBitEncoding L) natBitEncoding)
    (physicalTypeSearchSourceEncoding d)
  let cap : Program _ ℕ Source
      unaryNatBitEncoding :=
    publicAdaptivePhysicalFullSourceCapProgram
      P L scalarConstant exponent
  let copied : Program _ _ Source Source :=
    Program.identity Source
  exact (publicAdaptivePhysicalPreparedFoldProgram
    P L default operation scalar reset).comp
      (cap.fanout copied)

/-- The capped adaptive fold program runs the prepared fold with the full source cap of the source
    as its budget. -/
@[simp] theorem publicAdaptivePhysicalSourceCappedFoldProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (reset : PublicAdaptivePhysicalFullState P L)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d)))) :
    (publicAdaptivePhysicalSourceCappedFoldProgram
      P L default operation scalar
      scalarConstant exponent reset).run source =
      (publicAdaptivePhysicalPreparedFoldProgram
        P L default operation scalar reset).run
          ((publicAdaptivePhysicalFullSourceCapProgram
            P L scalarConstant exponent).run source,
            source) := by
  rfl

end SymPlGH.Problem.CaiChen
