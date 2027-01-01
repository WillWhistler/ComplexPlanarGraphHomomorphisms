module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedFold
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootOutput

/-!
# Exact source-paid adaptive root through the physical fold

The packet-derived lower frame gives an exact initial root. A
certified local step that preserves root exactness carries this
property through the literal action list. When the stack has
finished, the printed registry is a complete ray table for the
current successor marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every prefix of the fixed action schedule preserves the exact
weighted root, subject to local preservation of the certified state
and root row. The packet source supplies the support frame. -/
theorem sourcePaidAdaptiveStepClientProgram_rootExact_prefix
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
    (hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state))
    (consumed : List Unit) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run
        source
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (builtSourcePaidSuccessorSource_count P L hfinite
        fallback operation hmalTsev source)
      frame.2.1 frame.2.2
      (stateAfter
        (sourcePaidAdaptiveStepClientProgram P L fallback
          operation default capConstant capExponent).run
        ((sourcePaidAdaptiveInitialStateProgram P L fallback
          operation).run frame)
        consumed) := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil,
        builtSourcePaidSuccessorFrameProgram_run] using
        sourcePaidAdaptiveInitialStateProgram_rootExact P L
          fallback operation source.val
          (builtSourcePaidSuccessorSource_count P L hfinite
            fallback operation hmalTsev source)
          _ _
          (builtSourcePaidSuccessorFrameProgram_frame P L
            certificate hfinite fallback operation hmalTsev
            hcommon defaultRecord source)
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      have hcertified :=
        sourcePaidAdaptiveStepClientProgram_certified_prefix
          P L hfinite fallback operation hmalTsev
          defaultRecord default capConstant capExponent
          source hstep consumed0
      exact hrootStep _ hcertified ih

end SymPlGH.Problem.CaiChen
