module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankStep
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCappedSearch
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeBudgetedInvariant
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchMarkers
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeInitialState

/-!
# Rank-paid completion of physical type discovery

The checked controller has a fixed source and a strict rank at every
valid nonempty-stack state. Any unit-marker row longer than the
initial rank therefore ends with an empty stack. This is a theorem
about the actual source-paid transition fold; the costed class-label
oracle remains an explicit resource.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A generic natural rank certifies completion of a physical unit
fold: every unfinished step lowers rank, while a finished state
remains finished. -/
private theorem unitFold_done_of_rank_lt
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
        have hnext : rank (step (state, ())) < tail.length := by
          simp only [List.length_cons] at hbudget
          omega
        simpa only [foldWords, List.foldl_cons] using
          ih (step (state, ()))
            (hvalid state hstate) hnext

/-- The actual type-search client reaches an empty stack whenever
its physical marker row is longer than the initial polynomial rank.
The initialized source context and frame are carried unchanged by
every step. -/
theorem physicalTypeSearchClient_fold_empty_of_rank_budget
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (initial : PhysicalTypeSearchState d)
    (hinitial : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows initial)
    (actions : List Unit)
    (hbudget : physicalTypeSearchRank d
      (arity context) initial < actions.length) :
    (foldWords
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle).run
      (((context, (markers, rows)), initial),
        actions)).2.1.1 = [] := by
  let step := (physicalTypeSearchClientProgram
    contextEncoding d default operation
    arity support label oracle).run
  let source := (context, (markers, rows))
  let valid : PhysicalTypeSearchFullState Context d → Prop :=
    fun state => state.1 = source ∧
      IsValidPhysicalTypeSearchState
        default operation (support context)
        (label context) markers rows state.2
  let done : PhysicalTypeSearchFullState Context d → Prop :=
    fun state => state.2.1.1 = []
  let rank : PhysicalTypeSearchFullState Context d → ℕ :=
    fun state => physicalTypeSearchRank d
      (arity context) state.2
  have hvalid : ∀ state, valid state →
      valid (step (state, ())) := by
    intro state hstate
    constructor
    · change ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run state).1 = source
      rw [physicalTypeSearchStepProgram_preserves_source]
      exact hstate.1
    · change IsValidPhysicalTypeSearchState
        default operation (support context)
        (label context) markers rows
        ((physicalTypeSearchStepProgram
          contextEncoding d default operation
          arity support label oracle).run state).2
      rcases state with ⟨actualSource, mutable⟩
      change actualSource = source ∧ _ at hstate
      rcases hstate with ⟨rfl, hmutable⟩
      exact physicalTypeSearchStepProgram_preserves_valid
        contextEncoding d default operation hmalTsev
        arity support label oracle context hpreserves
        hpartition markers hlen rows hrows hframe
        mutable hmutable
  have hdone : ∀ state, done state →
      done (step (state, ())) := by
    intro state hstate
    rcases state with ⟨⟨c, ⟨m, r⟩⟩,
      ⟨⟨stack, cache⟩, lastRow⟩⟩
    cases stack with
    | nil =>
        change ((physicalTypeSearchStepProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((c, (m, r)), (([], cache), lastRow))).2.1.1 = []
        rw [physicalTypeSearchStepProgram_run_empty]
    | cons frame rest =>
        simp [done] at hstate
  have hdesc : ∀ state, valid state → ¬ done state →
      rank (step (state, ())) < rank state := by
    intro state hstate hnotDone
    rcases state with ⟨actualSource,
      ⟨⟨stack, cache⟩, lastRow⟩⟩
    change actualSource = source ∧ _ at hstate
    rcases hstate with ⟨rfl, hmutable⟩
    cases stack with
    | nil => exact False.elim (hnotDone rfl)
    | cons frame rest =>
        change physicalTypeSearchRank d (arity context)
            ((physicalTypeSearchStepProgram
              contextEncoding d default operation
              arity support label oracle).run
                ((context, (markers, rows)),
                  ((frame :: rest, cache), lastRow))).2 < _
        exact physicalTypeSearchStepProgram_rank_lt_of_valid
          contextEncoding d default operation hmalTsev
          arity support label oracle context hpreserves
          hpartition markers hlen rows hrows hframe
          frame rest cache lastRow hmutable
  exact unitFold_done_of_rank_lt step valid done rank
    hvalid hdone hdesc
    (source, initial) ⟨rfl, hinitial⟩ actions hbudget

/-- The physical marker writer prints strictly more actions than
the actual initializer's rank, whether the support frame is empty
or starts with a root witness. -/
theorem physicalTypeSearchMarkersProgram_gt_initial_rank
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    physicalTypeSearchRank d markers.length
      ((physicalTypeInitialStateProgram
        contextEncoding d).run
          (context, (markers, rows))).2 <
      ((physicalTypeSearchMarkersProgram
        contextEncoding d).run
          (context, (markers, rows))).length := by
  rw [physicalTypeInitialStateProgram_run,
    physicalTypeSearchMarkersProgram_run,
    List.length_replicate]
  by_cases hrow : rows.head?.isSome
  · simp only [hrow, ↓reduceIte]
    rw [physicalTypeSearchRank_root]
    unfold physicalTypeSearchReserveLimit
    omega
  · simp only [hrow]
    simp [physicalTypeSearchRank,
      physicalTypeSearchReserve,
      physicalTypeStackPendingCount,
      physicalTypeStackEnteredCount,
      emptyPhysicalTypeCache,
      physicalTypeSearchReserveLimit]

/-- The exact ordinary fold from the physical initializer has an
empty stack after the source-built marker row. This includes the
empty-support branch, which starts with an empty stack. -/
theorem physicalTypeSearchClient_initial_fold_empty
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let initial :=
      (physicalTypeInitialStateProgram
        contextEncoding d).run
          (context, (markers, rows))
    let actions :=
      (physicalTypeSearchMarkersProgram
        contextEncoding d).run
          (context, (markers, rows))
    (foldWords
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle).run
      (initial, actions)).2.1.1 = [] := by
  let initial :=
    (physicalTypeInitialStateProgram
      contextEncoding d).run
        (context, (markers, rows))
  let actions :=
    (physicalTypeSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows))
  have hvalid := physicalTypeInitialStateProgram_valid
    contextEncoding d default operation arity support label
    context markers hlen rows hrows hframe
  have hbudget := physicalTypeSearchMarkersProgram_gt_initial_rank
    contextEncoding d context markers rows
  rw [hlen] at hbudget
  simpa only [initial, actions,
    physicalTypeInitialStateProgram_run] using
    (physicalTypeSearchClient_fold_empty_of_rank_budget
      contextEncoding d default operation hmalTsev
      arity support label oracle context hpreserves
      hpartition markers hlen rows hrows hframe
      initial.2 hvalid actions hbudget)

end SymPlGH.Problem.CaiChen
