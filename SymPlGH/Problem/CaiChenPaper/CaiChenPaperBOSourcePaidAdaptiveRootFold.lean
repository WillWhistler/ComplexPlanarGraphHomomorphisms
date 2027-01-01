module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveCertifiedFold
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveRootPreservation
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveRootOutput

/-!
# Exact source-paid adaptive root through the physical fold under paper BO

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
theorem paperBOBuiltSourcePaidAdaptiveStepClientProgram_rootExact_prefix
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
    (hrootStep : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 state →
      IsExactSourcePaidAdaptiveRootOutput P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run state))
    (consumed : List Unit) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
      hBO fallback operation hmalTsev defaultRecord).run
        source
    IsExactSourcePaidAdaptiveRootOutput P L fallback
      operation source.val
      (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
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
        paperBOBuiltSourcePaidSuccessorFrameProgram_run] using
        sourcePaidAdaptiveInitialStateProgram_rootExact P L
          fallback operation source.val
          (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
            fallback operation hmalTsev source)
          _ _
          ((paperBOBuiltSourcePaidSuccessorSource_certifiedLowerFrame
              P L hBO fallback operation hmalTsev hcommon
              defaultRecord source).frame)
  | append_singleton consumed0 marker ih =>
      dsimp only
      rw [stateAfter_append_singleton,
        sourcePaidAdaptiveStepClientProgram_run]
      have hcertified :=
        paperBOBuiltSourcePaidAdaptiveStepClientProgram_certified_prefix
          P L hBO fallback operation hmalTsev
          defaultRecord default capConstant capExponent
          source hstep consumed0
      exact hrootStep _ hcertified ih

end SymPlGH.Problem.CaiChen
