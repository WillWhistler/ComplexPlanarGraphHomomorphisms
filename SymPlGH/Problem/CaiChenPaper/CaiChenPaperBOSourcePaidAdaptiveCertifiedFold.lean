module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveCertifiedState

/-!
# Certified source-paid adaptive successor fold under paper BO

The fixed runtime controller carries the checked CSP and its stored
packet stack. A local preservation theorem for its physical step
therefore certifies every actual search prefix. The original-source
state cap then makes the capped machine run those steps exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Local preservation of the exact source-paid invariant certifies
every prefix of the actual action schedule. -/
theorem paperBOBuiltSourcePaidAdaptiveStepClientProgram_certified_prefix
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (hstep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state))
    (consumed : List Unit) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
      hBO fallback operation hmalTsev defaultRecord).run
        source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2 default
      (stateAfter
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame)
        consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil] using
        paperBOBuiltSourcePaidAdaptiveInitialState_certified P L
          hBO fallback operation hmalTsev defaultRecord
          default source
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      exact hstep _ ih

/-- The source-built cap lets the fixed controller perform every
scheduled physical action, provided the concrete local step
preserves the exact semantic state. The premise has no runtime
Program or table advice. -/
theorem paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_exact_of_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (reset : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (source : PaperBOBuiltSourcePaidSuccessorSource P L hBO
      fallback operation hmalTsev)
    (hstep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state)) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
      hBO fallback operation hmalTsev defaultRecord).run source
    let cap := (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO
      fallback operation hmalTsev).run source
    (paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram P L hBO
      fallback operation hmalTsev defaultRecord default
      capConstant capExponent reset).run source =
      (cap, foldWords
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame,
          (adaptivePhysicalSearchMarkersProgram
            (sourcePaidPacketStackSourceEncoding P L fallback
              operation) d).run frame)) := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L hBO
    fallback operation hmalTsev defaultRecord).run source
  let cap := (paperBOBuiltSourcePaidAdaptiveCapProgram P L hBO fallback
    operation hmalTsev).run source
  have hprefix : ∀ consumed remaining,
      (adaptivePhysicalSearchMarkersProgram
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation) d).run frame = consumed ++ remaining →
      (sourcePaidAdaptiveControllerStateEncoding P L fallback
        operation).size
        (stateAfter
          (sourcePaidAdaptiveStepClientProgram P L fallback
            operation default capConstant capExponent).run
          ((sourcePaidAdaptiveInitialStateProgram P L fallback
            operation).run frame) consumed) ≤ cap := by
    intro consumed remaining _
    exact (paperBOBuiltSourcePaidAdaptiveStepClientProgram_certified_prefix
      P L hBO fallback operation hmalTsev defaultRecord
      default capConstant capExponent source hstep
      consumed).size_le_cap_of_paperBO P L hBO
        fallback operation hmalTsev hcommon defaultRecord
        default source _
  rw [paperBOBuiltSourcePaidAdaptiveSourceCappedFoldProgram_run,
    sourcePaidAdaptivePreparedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation) unitBitEncoding
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent)
      reset _ cap _ hprefix

end SymPlGH.Problem.CaiChen
