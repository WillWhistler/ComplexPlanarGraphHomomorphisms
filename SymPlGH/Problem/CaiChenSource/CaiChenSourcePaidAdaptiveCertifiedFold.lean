module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedState

/-!
# Certified source-paid adaptive successor fold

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
theorem sourcePaidAdaptiveStepClientProgram_certified_prefix
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (hstep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state))
    (consumed : List Unit) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run
        source
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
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
        builtSourcePaidAdaptiveInitialState_certified P L
          hfinite fallback operation hmalTsev defaultRecord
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
theorem sourcePaidAdaptiveSourceCappedFoldProgram_exact_of_certified
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (source : BuiltSourcePaidSuccessorSource P L hfinite
      fallback operation hmalTsev)
    (hstep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state)) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run source
    let cap := (sourcePaidAdaptiveCapProgram P L hfinite
      fallback operation hmalTsev).run source
    (sourcePaidAdaptiveSourceCappedFoldProgram P L hfinite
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
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  let cap := (sourcePaidAdaptiveCapProgram P L hfinite fallback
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
    exact (sourcePaidAdaptiveStepClientProgram_certified_prefix
      P L hfinite fallback operation hmalTsev defaultRecord
      default capConstant capExponent source hstep
      consumed).size_le_cap P L certificate hfinite
        fallback operation hmalTsev hcommon defaultRecord
        default source _
  rw [sourcePaidAdaptiveSourceCappedFoldProgram_run,
    sourcePaidAdaptivePreparedFoldProgram_run]
  exact cappedThreadFold_run_of_prefixBound
    (sourcePaidAdaptiveControllerStateEncoding P L fallback
      operation) unitBitEncoding
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent)
      reset _ cap _ hprefix

end SymPlGH.Problem.CaiChen
