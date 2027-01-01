module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalAction
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalFold
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalActionTrace
/-!
# Completion of the certified physical fold

Every nonempty certified controller transition is one literal action
and strictly lowers the adaptive physical rank. The source prints
more unit markers than the initial rank. Thus the actual source-paid
fold reaches an empty stack for any supplied Mal'tsev support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A unit-word fold finishes once its word is longer than the
strictly decreasing rank of its initial valid state. -/
theorem unitFold_done_of_rank_lt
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
theorem adaptivePhysicalSearchMarkersProgram_gt_public_initial_rank
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    adaptivePhysicalSearchRank d markers.length
      ((publicAdaptivePhysicalInitialStateProgram
        P L).run (base, (markers, rows))).2.2 <
      ((adaptivePhysicalSearchMarkersProgram
        (prodBitEncoding
          (checkedRawCSPBitEncoding L)
          natBitEncoding) d).run
            (base, (markers, rows))).length := by
  rw [publicAdaptivePhysicalInitialStateProgram_run,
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

end SymPlGH.Problem.CaiChen
