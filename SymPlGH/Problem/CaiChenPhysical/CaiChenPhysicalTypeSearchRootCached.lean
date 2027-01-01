module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRootExact

/-!
# Physical root-cache completion

When type search finishes on a nonempty relation, its exact returned
root row is present in the physical cache at level zero. The empty
relation has no type to cache. This is the last physical premise for
the successor-closure completeness theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- On completion, a nonempty root type has a literal cache row. -/
def IsCachedPhysicalRootOutput
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (state : PhysicalTypeSearchState d) : Prop :=
  state.1.1 = [] →
    (prefixType support label []).Nonempty →
      state.2.toFinset ∈
        physicalKnownTypesAt state.1.2 0

/-- An actual physical transition retains root-row cache membership
once complete, and each root return places the returned row at level
zero. -/
theorem physicalTypeSearchStepProgram_preserves_rootCached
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
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : PhysicalTypeSearchState d)
    (hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows state)
    (hroot : IsCachedPhysicalRootOutput
      (support context) (label context) state) :
    IsCachedPhysicalRootOutput
      (support context) (label context)
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)), state)).2 := by
  rcases state with ⟨⟨stack, cache⟩,
    lastRow⟩
  intro hempty hnonempty
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hroot rfl hnonempty
  | cons frame rest =>
      cases rest with
      | cons parent tail =>
          exact False.elim
            ((physicalTypeSearchStepProgram_parent_remains
              contextEncoding d default operation
              arity support label oracle context
              markers rows frame parent tail
              cache lastRow) hempty)
      | nil =>
          rcases hvalid with
            ⟨hcache, _, _, _, _, _, _,
              hdepth, _, _⟩
          have hpre : frame.2.1 = [] := by
            have hlenPre : frame.2.1.length = 0 := by
              simp only [IsDepthExactPhysicalTypeStack,
                List.length_singleton] at hdepth
              omega
            exact List.length_eq_zero_iff.mp hlenPre
          have hindex : 0 < cache.length := by
            rw [hcache.1]
            omega
          cases hentered : frame.1 with
          | true =>
              rw [physicalTypeSearchStepProgram_run_entered
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame [] hentered
                cache lastRow] at hempty ⊢
              cases hpending : frame.2.2.1 with
              | nil =>
                  rw [physicalTypeEnteredStepProgram_run_final
                    d default frame [] hpending cache
                    lastRow]
                  simp only [physicalTypeStackFinalizeProgram_run,
                    physicalTypeStackReturnProgram_run]
                  have hmem :=
                    insertPhysicalTypeProgram_new_row_mem
                      d cache 0 hindex
                      ((typeUnionProgram d).run
                        frame.2.2.2)
                  simpa only [hpre, List.length_nil]
                    using hmem
              | cons value remaining =>
                  rw [physicalTypeEnteredStepProgram_run_pending
                    d default frame [] value remaining
                    hpending cache lastRow] at hempty
                  simp [physicalTypeStackScheduleChildProgram_run,
                    hpending] at hempty
          | false =>
              rw [physicalTypeSearchStepProgram_run_unentered
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame [] hentered
                cache lastRow] at hempty ⊢
              let branch :=
                (physicalTypeStackTopQueryProgram
                  contextEncoding d default operation
                  arity support label oracle).run
                    ((context, ((markers, rows),
                        [frame])), cache)
              cases hhit : branch.2.1 with
              | true =>
                  obtain ⟨typeRow, hquery⟩ :=
                    (physicalTypeStackTopQueryProgram_hit_iff
                      contextEncoding d default operation
                      arity support label oracle context
                      markers rows frame [] cache).mp hhit
                  have hmem :=
                    completedPrefixTypeQueryProgram_hit_cachedAt
                      contextEncoding d default operation
                      arity support label oracle context
                      markers rows frame.2.1 cache
                      typeRow hquery
                  rw [physicalTypeUnenteredStepProgram_run_hit
                    contextEncoding d default operation
                    arity support label oracle context
                    markers rows frame [] cache lastRow
                    hhit]
                  rw [hpre] at hquery hmem
                  simpa only [physicalTypeStackHitReturnProgram_run,
                    hpre, hquery, Option.getD_some,
                    List.length_nil] using hmem
              | false =>
                  cases hterminal : branch.2.2 with
                  | true =>
                      have hmember :=
                        (physicalTypeStackTerminalReturnProgram_cache_growth
                          contextEncoding d default operation
                          arity support label oracle context
                          markers rows frame.2.1 cache
                          [frame]
                          (by simpa only [hpre,
                            List.length_nil] using hindex)).2
                      rw [physicalTypeUnenteredStepProgram_run_terminal
                        contextEncoding d default operation
                        arity support label oracle context
                        markers rows frame [] cache lastRow
                        hhit hterminal]
                      -- The terminal client inserts its physically
                      -- printed type row at the root cache level.
                      simpa only [physicalTypeStackTerminalReturnProgram_run,
                        hpre, List.length_nil] using hmember
                  | false =>
                      rw [physicalTypeUnenteredStepProgram_run_enter
                        contextEncoding d default operation
                        arity support label oracle context
                        markers rows frame [] cache lastRow
                        hhit hterminal] at hempty
                      simp [physicalTypeStackEnterFromFrameProgram_run]
                        at hempty

/-- The source-built initializer satisfies the conditional root
cache invariant, including the empty-relation branch. -/
theorem physicalTypeInitialStateProgram_rootCached
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame
      (support context)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsCachedPhysicalRootOutput
      (support context) (label context)
      ((physicalTypeInitialStateProgram
        contextEncoding d).run
          (context, (markers, rows))).2 := by
  rw [physicalTypeInitialStateProgram_run]
  cases rows with
  | nil =>
      intro _ hnonempty
      obtain ⟨classId, hclass⟩ := hnonempty
      obtain ⟨tuple, htuple, _, _⟩ :=
        (mem_prefixType_iff
          (support context) (label context)
          [] classId).1 hclass
      obtain ⟨witness, hwitness⟩ :=
        hframe.nonempty_of_nonempty tuple htuple
      simp at hwitness
  | cons row rest =>
      simp [IsCachedPhysicalRootOutput]

/-- Every prefix of the source-paid physical marker fold retains
conditional membership of its root output in the physical cache. -/
theorem physicalTypeSearchClient_stateAfter_rootCached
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
      (label context) markers rows initialState)
    (hroot : IsCachedPhysicalRootOutput
      (support context) (label context) initialState)
    (consumed : List Unit) :
    IsCachedPhysicalRootOutput
      (support context) (label context)
      (stateAfter
        (physicalTypeSearchClientProgram
          contextEncoding d default operation
          arity support label oracle).run
        ((context, (markers, rows)),
          initialState) consumed).2 := by
  induction consumed using List.reverseRecOn with
  | nil =>
      simpa only [stateAfter_nil] using hroot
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
      have hvalid : IsValidPhysicalTypeSearchState
          default operation (support context)
          (label context) markers rows current.2 :=
        physicalTypeSearchClient_stateAfter_valid
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves hpartition markers
          hlen rows hrows hframe initialState
          hinitial consumed
      change IsCachedPhysicalRootOutput
        (support context) (label context)
          current.2 at ih
      change IsCachedPhysicalRootOutput
        (support context) (label context)
          ((physicalTypeSearchStepProgram
            contextEncoding d default operation
            arity support label oracle).run
              current).2
      rcases current with ⟨source, mutable⟩
      simp only at hsource
      subst source
      exact physicalTypeSearchStepProgram_preserves_rootCached
        contextEncoding d default operation
        arity support label oracle context
        markers rows mutable hvalid ih

/-- The actual fold has a cached root output whenever its root type
is nonempty. -/
theorem physicalTypeSearchClient_initial_fold_rootCached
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
    IsCachedPhysicalRootOutput
      (support context) (label context)
      (foldWords
        (physicalTypeSearchClientProgram
          contextEncoding d default operation
          arity support label oracle).run
        (initial, actions)).2 := by
  let initial :=
    (physicalTypeInitialStateProgram
      contextEncoding d).run
        (context, (markers, rows))
  let actions :=
    (physicalTypeSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows))
  have hvalid :=
    physicalTypeInitialStateProgram_valid
      contextEncoding d default operation
      arity support label context markers
      hlen rows hrows hframe
  have hroot :=
    physicalTypeInitialStateProgram_rootCached
      contextEncoding d arity support label
      context markers rows hframe
  simpa only [initial, actions,
    foldWords_eq_stateAfter,
    physicalTypeInitialStateProgram_run] using
    (physicalTypeSearchClient_stateAfter_rootCached
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe initial.2
      hvalid hroot actions)

/-- At prefix length zero there is one possible prefix. The root
type list is empty for an empty relation and a singleton otherwise. -/
private theorem levelTypes_zero_eq
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d) :
    levelTypes support label 0 =
      if (prefixType support label []).Nonempty then
        {prefixType support label []}
      else ∅ := by
  classical
  simp [levelTypes, Finset.filter_singleton]

/-- Exact output, literal root cache membership, and cache
faithfulness discharge the root-completeness premise used by
Cai–Chen's successor-closure theorem. -/
theorem physicalTypeSearchState_root_complete
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : PhysicalTypeSearchState d)
    (hvalid : IsValidPhysicalTypeSearchState
      default operation support label markers rows
        state)
    (hempty : state.1.1 = [])
    (hrootExact : IsExactPhysicalRootOutput
      support label state)
    (hrootCached : IsCachedPhysicalRootOutput
      support label state) :
    physicalKnownTypes state.1.2
      ⟨0, Nat.zero_lt_succ n⟩ =
        levelTypes support label 0 := by
  classical
  have hpartial :=
    physicalKnownTypes_partial support label
      state.1.2 hvalid.1
  apply Finset.Subset.antisymm
  · exact hpartial ⟨0, Nat.zero_lt_succ n⟩
  · rw [levelTypes_zero_eq]
    by_cases hnonempty :
        (prefixType support label []).Nonempty
    · simp only [ite_eq_left hnonempty,
        Finset.singleton_subset_iff]
      have hmem :=
        hrootCached hempty hnonempty
      rw [hrootExact hempty] at hmem
      change prefixType support label [] ∈
        physicalKnownTypesAt state.1.2 0
      exact hmem
    · simp [hnonempty]

/-- The actual costed budgeted physical search constructs a complete
type cache at every prefix level. This invokes the checked
successor-closure theorem using the newly established root cache
membership; the costed class-label oracle and source frame remain
explicit. -/
theorem physicalTypeBudgetedSearchProgram_initial_cache_complete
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
    (reset : PhysicalTypeSearchFullState Context d)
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
    let result :=
      (physicalTypeBudgetedSearchProgram
        contextEncoding d default operation
        arity support label oracle reset).run
          initial
    ∀ level : Fin (arity context + 1),
      physicalKnownTypes result.2.2.1.2 level =
        levelTypes (support context)
          (label context) level.val := by
  dsimp only
  rw [physicalTypeBudgetedSearchProgram_exact_from_initial
    contextEncoding d default operation hmalTsev
    arity support label oracle reset context hpreserves
    hpartition markers hlen rows hrows hframe]
  let initial :=
    (physicalTypeInitialStateProgram
      contextEncoding d).run
        (context, (markers, rows))
  let actions :=
    (physicalTypeSearchMarkersProgram
      contextEncoding d).run
        (context, (markers, rows))
  let final :=
    foldWords
      (physicalTypeSearchClientProgram
        contextEncoding d default operation
        arity support label oracle).run
      (initial, actions)
  have hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows final.2 := by
    simpa only [final, initial, actions,
      foldWords_eq_stateAfter] using
      (physicalTypeSearchClient_initial_stateAfter_valid
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe actions)
  have hempty : final.2.1.1 = [] := by
    simpa only [final, initial, actions] using
      (physicalTypeSearchClient_initial_fold_empty
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe)
  have hrootExact : IsExactPhysicalRootOutput
      (support context) (label context) final.2 := by
    simpa only [final, initial, actions] using
      (physicalTypeSearchClient_initial_fold_rootExact
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe)
  have hrootCached : IsCachedPhysicalRootOutput
      (support context) (label context) final.2 := by
    simpa only [final, initial, actions] using
      (physicalTypeSearchClient_initial_fold_rootCached
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe)
  have hrootComplete :=
    physicalTypeSearchState_root_complete
      default operation (support context)
      (label context) markers rows final.2
      hvalid hempty hrootExact hrootCached
  exact physicalKnownTypes_complete
    (support context) (label context)
    final.2.1.2 hvalid.1 hvalid.2.1
    hrootComplete

end SymPlGH.Problem.CaiChen
