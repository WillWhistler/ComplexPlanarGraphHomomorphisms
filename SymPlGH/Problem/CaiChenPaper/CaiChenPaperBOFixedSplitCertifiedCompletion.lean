module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitCertifiedAction
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCertifiedCompletion

/-!
Completion of the certified physical step client under the paper's purified BO hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Under block orthogonality, the adaptive steps complete with a certified state. -/
theorem publicAdaptivePhysicalStepClientProgram_certified_complete_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    exact publicAdaptivePhysicalStepProgram_certified_at_of_paperBO
      P L hBO default operation hmalTsev scalar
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
      publicAdaptivePhysicalStepProgram_certified_action_at_of_paperBO
        P L hBO default operation hmalTsev scalar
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
  exact unitFold_done_of_rank_lt step valid done rank
    hvalid hdone hdesc initial hinitial actions hbudget

end SymPlGH.Problem.CaiChen
