module

public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorRootAction
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedCompletion

/-!
# Completion of a semantically certified successor search

The source-paid physical search finishes within its fixed action
schedule when the stored lower frame satisfies the semantic
certificate. Every nonempty action decreases the physical rank.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem semanticUnitFold_done_of_rank_lt
    {State : Type}
    (step : State × Unit → State)
    (valid done : State → Prop)
    (rank : State → ℕ)
    (hvalid : ∀ state, valid state → valid (step (state, ())))
    (hdone : ∀ state, done state → done (step (state, ())))
    (hdesc : ∀ state, valid state → ¬ done state →
      rank (step (state, ())) < rank state)
    (state : State) (hstate : valid state)
    (markers : List Unit)
    (hbudget : rank state < markers.length) :
    done (foldWords step (state, markers)) := by
  have hstay : ∀ current : State, done current →
      ∀ rest : List Unit,
        done (foldWords step (current, rest)) := by
    intro current hcurrent rest
    induction rest generalizing current with
    | nil => simpa [foldWords] using hcurrent
    | cons _ tail ih =>
        simp only [foldWords, List.foldl_cons]
        exact ih (step (current, ()))
          (hdone current hcurrent)
  induction markers generalizing state with
  | nil => simp at hbudget
  | cons _ tail ih =>
      by_cases hfinished : done state
      · exact hstay state hfinished (_ :: tail)
      · have hrank := hdesc state hstate hfinished
        have hnext : rank (step (state, ())) <
            tail.length := by
          simp only [List.length_cons] at hbudget
          omega
        simpa only [foldWords, List.foldl_cons] using
          ih (step (state, ()))
            (hvalid state hstate) hnext

/-- The fixed source-generated action list empties the physical
call stack for every certified successor frame. -/
theorem certifiedSourcePaidAdaptiveStepClient_complete
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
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
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : CertifiedSourcePaidSuccessorSource P L fallback
      operation defaultRecord) :
    let frame := (certifiedSourcePaidSuccessorFrameProgram P L
      fallback operation defaultRecord).run source
    let initial := (sourcePaidAdaptiveInitialStateProgram P L
      fallback operation).run frame
    let actions := (adaptivePhysicalSearchMarkersProgram
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) d).run frame
    (foldWords
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent).run
      (initial, actions)).2.2.1.1 = [] := by
  let frame := (certifiedSourcePaidSuccessorFrameProgram P L
    fallback operation defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let step := (sourcePaidAdaptiveStepClientProgram P L fallback
    operation default capConstant capExponent).run
  let valid := IsCertifiedSourcePaidAdaptiveFoldState P L
    fallback operation source.val
    (source.property.count P L fallback operation
      defaultRecord source.val)
    frame.2.1 frame.2.2 default
  let done : SourcePaidAdaptivePhysicalFullState P L fallback
      operation → Prop :=
    fun state => state.2.2.1.1 = []
  let rank : SourcePaidAdaptivePhysicalFullState P L fallback
      operation → ℕ :=
    fun state => adaptivePhysicalSearchRank d
      (sourcePaidSuccessorPrefixArity P L fallback
        operation source.val) state.2.2
  have hvalid : ∀ state, valid state →
      valid (step (state, ())) := by
    intro state hstate
    exact source.property.step_certified P L hfinite fallback
      operation hmalTsev hcommon defaultRecord default
      capConstant capExponent hexactRow source.val state hstate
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
      IsCertifiedSourcePaidSuccessorLowerFrame.step_action
        P L hfinite fallback
        operation hmalTsev hcommon defaultRecord default
        capConstant capExponent hexactRow source state hstate
        hnonempty
    exact hphysical.rank_lt
  have hinitial : valid initial :=
    sourcePaidAdaptiveInitialStateProgram_certified P L fallback
      operation source.val
      (source.property.count P L fallback operation
        defaultRecord source.val)
      frame.2.1 source.property.markers frame.2.2 default
  have hbudget : rank initial < actions.length := by
    change adaptivePhysicalSearchRank d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val) initial.2.2 < actions.length
    rw [← source.property.markers]
    exact adaptivePhysicalSearchMarkersProgram_gt_sourcePaid_initial_rank
      P L fallback operation source.val frame.2.1 frame.2.2
  exact semanticUnitFold_done_of_rank_lt step valid done rank
    hvalid hdone hdesc initial hinitial actions hbudget

end SymPlGH.Problem.CaiChen
