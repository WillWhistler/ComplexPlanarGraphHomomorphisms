module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchBounded

/-!
# Prefix invariants imply source-budget exactness

The costed search step carries the public context and supplied frame
unchanged. Therefore the source-built cap is the same at every
iteration. If every ordinary prefix state satisfies the combined
semantic and size invariant, the capped fold takes no reset branch
and is exactly the ordinary controller fold.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- One physical search step keeps its public context and source
frame literally unchanged. -/
theorem physicalTypeSearchStepProgram_preserves_source
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (state : PhysicalTypeSearchFullState
      Context d) :
    ((physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        state).1 = state.1 := by
  rcases state with ⟨source, mutable⟩
  simp [physicalTypeSearchStepProgram]

/-- Every ordinary fold prefix retains the exact input context and
source frame. -/
theorem physicalTypeSearchClient_stateAfter_source
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (initial : PhysicalTypeSearchFullState
      Context d)
    (consumed : List Unit) :
    (stateAfter
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle).run
      initial consumed).1 = initial.1 := by
  induction consumed using List.reverseRecOn with
  | nil => rfl
  | append_singleton consumed marker ih =>
      rw [stateAfter_append_singleton,
        physicalTypeSearchClientProgram_run,
        physicalTypeSearchStepProgram_preserves_source,
        ih]

/-- Valid ordinary prefix states fit the source-built cap, so the
budgeted costed search agrees with the exact ordinary fold. Validity
of the prefix states is the hypothesis. -/
theorem physicalTypeBudgetedSearchProgram_exact_of_validPrefixes
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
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
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (initialState : PhysicalTypeSearchState d)
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (hvalid : ∀ consumed remaining,
      (physicalTypeSearchMarkersProgram
        contextEncoding d).run
          (context, (markers, rows)) =
            consumed ++ remaining →
      IsValidPhysicalTypeSearchState
        default operation (support context)
        (label context) markers rows
        (stateAfter
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          ((context, (markers, rows)),
            initialState) consumed).2) :
    (physicalTypeBudgetedSearchProgram
      contextEncoding d default operation
      arity support label oracle reset).run
        ((context, (markers, rows)),
          initialState) =
      ((physicalTypeSearchCapProgram
          contextEncoding d).run
            (context, (markers, rows)),
        foldWords
          (physicalTypeSearchClientProgram
            contextEncoding d default operation
            arity support label oracle).run
          (((context, (markers, rows)),
              initialState),
            (physicalTypeSearchMarkersProgram
              contextEncoding d).run
                (context, (markers, rows)))) := by
  apply physicalTypeBudgetedSearchProgram_exact_of_prefixBound
    contextEncoding d default operation
      arity support label oracle reset
      ((context, (markers, rows)),
        initialState)
  intro consumed remaining hsplit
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
  have hv := hvalid consumed remaining
    hsplit
  change IsValidPhysicalTypeSearchState
    default operation (support context)
      (label context) markers rows current.2
    at hv
  change (physicalTypeSearchFullStateEncoding
    contextEncoding d).size current ≤
      (physicalTypeSearchCapProgram
        contextEncoding d).run
          (context, (markers, rows))
  rcases current with ⟨source, mutable⟩
  simp only at hsource
  subst source
  rcases mutable with ⟨⟨stack, cache⟩,
    lastRow⟩
  rcases hv with
    ⟨hcache, _, hstack, _, _, _, _, _,
      _, hlast⟩
  exact physicalTypeSearchFullState_size_le_sourceCap
    contextEncoding d (arity context)
    (support context) (label context)
    hpartition context markers hlen rows
    stack hstack cache hcache lastRow
      hlast

end SymPlGH.Problem.CaiChen
