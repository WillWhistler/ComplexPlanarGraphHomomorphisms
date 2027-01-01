module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedController
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedCompletion

/-!
Completion of the certified public adaptive physical step client: the source-generated marker list
is long enough for the scheduler to reach a completed certified state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem unitFold_done_of_rank_lt_local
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

/-- The source-generated marker list is longer than the initial
adaptive rank, whether the support frame starts with a row or is
empty. -/

theorem publicAdaptivePhysicalStepClientProgram_certified_complete_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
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
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let source := (base, (markers, rows))
    let initial :=
      (publicAdaptivePhysicalInitialStateProgram
        P L).run source
    let actions :=
      (adaptivePhysicalSearchMarkersProgram
        (prodBitEncoding
          (checkedRawCSPBitEncoding L)
          natBitEncoding) d).run source
    (foldWords
      (publicAdaptivePhysicalStepClientProgram
        P L default operation scalar).run
      (initial, actions)).2.2.1.1 = [] := by
  let source := (base, (markers, rows))
  let initial :=
    (publicAdaptivePhysicalInitialStateProgram
      P L).run source
  let actions :=
    (adaptivePhysicalSearchMarkersProgram
      (prodBitEncoding
        (checkedRawCSPBitEncoding L)
        natBitEncoding) d).run source
  let step :=
    (publicAdaptivePhysicalStepClientProgram
      P L default operation scalar).run
  let valid := IsCertifiedAdaptivePhysicalFoldState
    P L base hcount markers rows default operation
  let done : PublicAdaptivePhysicalFullState P L → Prop :=
    fun state => state.2.2.1.1 = []
  let rank : PublicAdaptivePhysicalFullState P L → ℕ :=
    fun state => adaptivePhysicalSearchRank d
      (originalMarginalPrefixArity P L base)
      state.2.2
  have hvalid : ∀ state, valid state →
      valid (step (state, ())) := by
    intro state hstate
    exact publicAdaptivePhysicalStepProgram_certified_at
      P L hfinite default operation hmalTsev scalar
      base hcount hscalar hpreserves markers hlen
      rows hrows hframe state hstate
  have hdone : ∀ state, done state →
      done (step (state, ())) := by
    intro state hstate
    change state.2.2.1.1 = [] at hstate
    change ((publicAdaptivePhysicalStepProgram
      P L default operation scalar).run state).2.2.1.1 = []
    rw [publicAdaptivePhysicalStepProgram_run_of_empty
      P L default operation scalar state hstate]
    exact hstate
  have hdesc : ∀ state, valid state → ¬ done state →
      rank (step (state, ())) < rank state := by
    intro state hstate hnotDone
    have hnonempty : state.2.2.1.1 ≠ [] := hnotDone
    obtain ⟨calls, misses, haction⟩ :=
      publicAdaptivePhysicalStepProgram_certified_action_at
        P L hfinite default operation hmalTsev scalar
        base hcount hscalar hpreserves markers hlen
        rows hrows hframe state hstate hnonempty
    exact haction.rank_lt
  have hinitial : valid initial :=
    publicAdaptivePhysicalInitialStateProgram_certified
      P L base hcount markers hlen rows
      default operation
  have hbudget : rank initial < actions.length := by
    change adaptivePhysicalSearchRank d
      (originalMarginalPrefixArity P L base)
      initial.2.2 < actions.length
    rw [← hlen]
    exact adaptivePhysicalSearchMarkersProgram_gt_public_initial_rank
      P L base markers rows
  exact unitFold_done_of_rank_lt_local step valid done rank
    hvalid hdone hdesc initial hinitial actions hbudget

end SymPlGH.Problem.CaiChen
