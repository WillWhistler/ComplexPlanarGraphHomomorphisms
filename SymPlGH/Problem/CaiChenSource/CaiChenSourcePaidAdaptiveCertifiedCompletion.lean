module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedFold
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace

/-!
# Completion of the source-paid adaptive successor scheduler

The fixed marker list exceeds the rank of the packet-derived root.
Every nonempty certified transition that is a literal physical
action decreases rank, and the empty-stack step is the identity.
These facts make the complete scheduled fold finish its physical
call stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- An empty source-paid physical stack remains fixed under later
scheduled actions, including all packet and registry fields. -/
theorem sourcePaidAdaptivePhysicalStepProgram_run_of_empty
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (state : SourcePaidAdaptivePhysicalFullState P L fallback
      operation)
    (hstack : state.2.2.1.1 = []) :
    (sourcePaidAdaptivePhysicalStepProgram P L fallback
      operation default capConstant capExponent).run state =
        state := by
  rcases state with
    ⟨static, ⟨registry, ⟨⟨stack, cache⟩, lastRow⟩⟩⟩
  change stack = [] at hstack
  subst stack
  rw [sourcePaidAdaptivePhysicalStepProgram_run]
  simp [publicAdaptivePhysicalEnteredStepProgram]

/-- The fixed marker budget is longer than the physical rank of
the actual source-paid root, including an empty support frame. -/
theorem adaptivePhysicalSearchMarkersProgram_gt_sourcePaid_initial_rank
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    adaptivePhysicalSearchRank d markers.length
      ((sourcePaidAdaptiveInitialStateProgram P L fallback
        operation).run (source, (markers, rows))).2.2 <
      ((adaptivePhysicalSearchMarkersProgram
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation) d).run
          (source, (markers, rows))).length := by
  rw [sourcePaidAdaptiveInitialStateProgram_run,
    adaptivePhysicalSearchMarkersProgram_root_length]
  by_cases hroot : rows.head?.isSome
  · simp only [hroot, ↓reduceIte]
    omega
  · simp only [hroot, Bool.false_eq_true, ↓reduceIte]
    simp [adaptivePhysicalSearchRank,
      adaptivePhysicalSearchReserve,
      physicalTypeStackPendingCount,
      physicalTypeStackEnteredCount,
      physicalTypeRootFrame,
      emptyPhysicalTypeCache]

/-- A unit fold whose rank drops reaches completion. -/
theorem sourcePaidUnitFold_done_of_rank_lt
    {State : Type}
    (step : State × Unit → State)
    (valid done : State → Prop)
    (rank : State → ℕ)
    (hvalid : ∀ state, valid state →
      valid (step (state, ())))
    (hdone : ∀ state, done state →
      done (step (state, ())))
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

/-- A certified source-paid controller whose nonempty steps are
literal rank-decreasing physical actions finishes the call stack
within its fixed source-generated marker budget. -/
theorem sourcePaidAdaptiveStepClientProgram_certified_complete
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
    (haction : ∀ state : SourcePaidAdaptivePhysicalFullState P L
      fallback operation,
      let frame := (builtSourcePaidSuccessorFrameProgram P L
        hfinite fallback operation hmalTsev defaultRecord).run
          source
      IsCertifiedSourcePaidAdaptiveFoldState P L fallback
        operation source.val
        (builtSourcePaidSuccessorSource_count P L hfinite
          fallback operation hmalTsev source)
        frame.2.1 frame.2.2 default state →
      state.2.2.1.1 ≠ [] →
      ∃ calls misses,
        AdaptivePhysicalAction d
          (sourcePaidSuccessorPrefixArity P L fallback
            operation source.val) state.2.2
          ((sourcePaidAdaptivePhysicalStepProgram P L
            fallback operation default capConstant
              capExponent).run state).2.2
          calls misses) :
    let frame := (builtSourcePaidSuccessorFrameProgram P L
      hfinite fallback operation hmalTsev defaultRecord).run source
    let initial := (sourcePaidAdaptiveInitialStateProgram P L
      fallback operation).run frame
    let actions := (adaptivePhysicalSearchMarkersProgram
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation) d).run frame
    (foldWords
      (sourcePaidAdaptiveStepClientProgram P L fallback
        operation default capConstant capExponent).run
      (initial, actions)).2.2.1.1 = [] := by
  let frame := (builtSourcePaidSuccessorFrameProgram P L hfinite
    fallback operation hmalTsev defaultRecord).run source
  let initial := (sourcePaidAdaptiveInitialStateProgram P L
    fallback operation).run frame
  let actions := (adaptivePhysicalSearchMarkersProgram
    (sourcePaidPacketStackSourceEncoding P L fallback
      operation) d).run frame
  let step := (sourcePaidAdaptiveStepClientProgram P L fallback
    operation default capConstant capExponent).run
  let valid := IsCertifiedSourcePaidAdaptiveFoldState P L
    fallback operation source.val
    (builtSourcePaidSuccessorSource_count P L hfinite
      fallback operation hmalTsev source)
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
    builtSourcePaidAdaptiveInitialState_certified P L
      hfinite fallback operation hmalTsev defaultRecord
      default source
  have hbudget : rank initial < actions.length := by
    change adaptivePhysicalSearchRank d
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source.val) initial.2.2 < actions.length
    rw [← builtSourcePaidSuccessorFrameProgram_markers P L
      hfinite fallback operation hmalTsev defaultRecord
      source]
    exact adaptivePhysicalSearchMarkersProgram_gt_sourcePaid_initial_rank
      P L fallback operation source.val frame.2.1 frame.2.2
  exact sourcePaidUnitFold_done_of_rank_lt step valid done rank
    hvalid hdone hdesc initial hinitial actions hbudget

end SymPlGH.Problem.CaiChen
