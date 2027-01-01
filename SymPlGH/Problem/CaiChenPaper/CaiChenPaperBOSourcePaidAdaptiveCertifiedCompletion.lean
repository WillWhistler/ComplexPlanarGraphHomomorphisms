module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidAdaptiveCertifiedFold
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedCompletion

/-!
# Completion of the paper-BO adaptive successor scheduler

The source-built lower frame fixes the physical root rank. Each
certified nonempty action decreases that rank, and the source-generated
marker list has enough steps to finish the stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the adaptive steps complete with a certified state. -/
theorem paperBOBuiltSourcePaidAdaptiveStepClientProgram_certified_complete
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
        hBO fallback operation hmalTsev defaultRecord).run source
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
    (haction : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
        hBO fallback operation hmalTsev defaultRecord).run source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      state.2.2.1.1 ≠ [] →
      ∃ calls misses,
        AdaptivePhysicalAction d
          (sourcePaidSuccessorPrefixArity P L fallback
            operation source.val) state.2.2
          ((sourcePaidAdaptivePhysicalStepProgram P L fallback
            operation default capConstant capExponent).run state).2.2
          calls misses) :
    let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
      hBO fallback operation hmalTsev defaultRecord).run source
    let initial := (sourcePaidAdaptiveInitialStateProgram P L
      fallback operation).run frame
    let actions := (adaptivePhysicalSearchMarkersProgram
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) d).run frame
    (foldWords
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent).run
      (initial, actions)).2.2.1.1 = [] := by
  let frame := (paperBOBuiltSourcePaidSuccessorFrameProgram P L
    hBO fallback operation hmalTsev defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let step := (sourcePaidAdaptiveStepClientProgram P L fallback
    operation default capConstant capExponent).run
  let valid := IsCertifiedSourcePaidAdaptiveFoldState P L
    fallback operation source.val
    (paperBOBuiltSourcePaidSuccessorSource_count P L hBO
      fallback operation hmalTsev source)
    frame.2.1 frame.2.2 default
  let done : SourcePaidAdaptivePhysicalFullState P L fallback
      operation → Prop := fun state => state.2.2.1.1 = []
  let rank : SourcePaidAdaptivePhysicalFullState P L fallback
      operation → ℕ :=
    fun state => adaptivePhysicalSearchRank d
      (sourcePaidSuccessorPrefixArity P L fallback
        operation source.val) state.2.2
  have hvalid : ∀ state, valid state →
      valid (step (state, ())) := by
    intro state hstate
    exact hstep state hstate
  have hdone : ∀ state, done state →
      done (step (state, ())) := by
    intro state hstate
    change state.2.2.1.1 = [] at hstate
    change ((sourcePaidAdaptivePhysicalStepProgram P L
      fallback operation default capConstant capExponent).run
        state).2.2.1.1 = []
    rw [sourcePaidAdaptivePhysicalStepProgram_run_of_empty
      P L fallback operation default capConstant capExponent
      state hstate]
    exact hstate
  have hdesc : ∀ state, valid state → ¬ done state →
      rank (step (state, ())) < rank state := by
    intro state hstate hnotDone
    have hnonempty : state.2.2.1.1 ≠ [] := hnotDone
    obtain ⟨calls, misses, hphysical⟩ :=
      haction state hstate hnonempty
    exact hphysical.rank_lt
  have hinitial : valid initial :=
    paperBOBuiltSourcePaidAdaptiveInitialState_certified P L
      hBO fallback operation hmalTsev defaultRecord default source
  have hbudget : rank initial < actions.length := by
    change adaptivePhysicalSearchRank d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val) initial.2.2 < actions.length
    rw [← paperBOBuiltSourcePaidSuccessorFrameProgram_markers P L
      hBO fallback operation hmalTsev defaultRecord source]
    exact adaptivePhysicalSearchMarkersProgram_gt_sourcePaid_initial_rank
      P L fallback operation source.val frame.2.1 frame.2.2
  exact sourcePaidUnitFold_done_of_rank_lt step valid done rank
    hvalid hdone hdesc initial hinitial actions hbudget

end SymPlGH.Problem.CaiChen
