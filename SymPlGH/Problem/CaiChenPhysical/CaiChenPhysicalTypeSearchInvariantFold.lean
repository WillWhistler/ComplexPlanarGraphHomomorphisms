module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchInvariantStep

/-!
# Invariants through every source-paid search prefix

The actual initializer starts in a valid physical state for both
empty and nonempty supplied frames. The actual controller preserves
that state. Induction over consumed unit markers therefore proves
every ordinary prefix state fits the source-built unary cap, so the
budgeted capped fold agrees with the ordinary search fold without a
separate size hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every ordinary controller-fold prefix preserves the complete
semantic and size invariant from a valid initial state. -/
theorem physicalTypeSearchClient_stateAfter_valid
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
    (initialState : PhysicalTypeSearchState d)
    (hinitial : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
        initialState)
    (consumed : List Unit) :
    IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
      (stateAfter
        (physicalTypeSearchClientProgram
          contextEncoding d default operation
          arity support label oracle).run
        ((context, (markers, rows)),
          initialState) consumed).2 := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil] using hinitial
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton,
        physicalTypeSearchClientProgram_run]
      let current :=
        stateAfter
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          ((context, (markers, rows)),
            initialState) consumed
      have hsource : current.1 =
          (context, (markers, rows)) :=
        physicalTypeSearchClient_stateAfter_source
          contextEncoding d default operation
          arity support label oracle
          ((context, (markers, rows)),
            initialState) consumed
      change IsValidPhysicalTypeSearchState
        default operation (support context)
        (label context) markers rows current.2
        at ih
      change IsValidPhysicalTypeSearchState
        default operation (support context)
        (label context) markers rows
        ((physicalTypeSearchStepProgram
          contextEncoding d default operation
          arity support label oracle).run
            current).2
      rcases current with ⟨source, mutable⟩
      simp only at hsource
      subst source
      exact physicalTypeSearchStepProgram_preserves_valid
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe mutable ih

/-- Every fold prefix from the actual source-built initial state is
valid. This includes an empty relation, whose initial stack is
already empty. -/
theorem physicalTypeSearchClient_initial_stateAfter_valid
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
    (consumed : List Unit) :
    IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
      (stateAfter
        (physicalTypeSearchClientProgram
          contextEncoding d default operation
          arity support label oracle).run
        ((physicalTypeInitialStateProgram
          contextEncoding d).run
            (context, (markers, rows)))
        consumed).2 := by
  have hinitial :=
    physicalTypeInitialStateProgram_valid
      contextEncoding d default operation
      arity support label context markers
      hlen rows hrows hframe
  rw [physicalTypeInitialStateProgram_run]
    at hinitial ⊢
  exact physicalTypeSearchClient_stateAfter_valid
    contextEncoding d default operation
    hmalTsev arity support label oracle
    context hpreserves hpartition markers
    hlen rows hrows hframe _
    hinitial consumed

/-- The source-built cap is sufficient for every actual search
prefix. Hence the costed budgeted program runs the exact ordinary
fold on its source-built physical action marker list. -/
theorem physicalTypeBudgetedSearchProgram_exact_from_initial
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
    (reset : PhysicalTypeSearchFullState
      Context d)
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
    (physicalTypeBudgetedSearchProgram
      contextEncoding d default operation
      arity support label oracle reset).run
        initial =
      ((physicalTypeSearchCapProgram
          contextEncoding d).run
            (context, (markers, rows)),
        foldWords
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          (initial,
            (physicalTypeSearchMarkersProgram
              contextEncoding d).run
                (context, (markers, rows)))) := by
  dsimp only
  rw [physicalTypeInitialStateProgram_run]
  apply physicalTypeBudgetedSearchProgram_exact_of_validPrefixes
    contextEncoding d default operation
      arity support label oracle reset
      context markers hlen rows _
      hpartition
  intro consumed remaining _
  have hinitial :=
    physicalTypeInitialStateProgram_valid
      contextEncoding d default operation
      arity support label context markers
      hlen rows hrows hframe
  rw [physicalTypeInitialStateProgram_run]
    at hinitial
  exact physicalTypeSearchClient_stateAfter_valid
    contextEncoding d default operation
    hmalTsev arity support label oracle
    context hpreserves hpartition markers
    hlen rows hrows hframe _
    hinitial consumed

end SymPlGH.Problem.CaiChen
