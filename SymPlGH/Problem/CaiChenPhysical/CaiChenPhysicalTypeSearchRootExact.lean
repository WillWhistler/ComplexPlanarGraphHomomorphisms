module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeSearchRankCompletion

/-!
# Exact root output of physical type discovery

The source-paid controller already preserves semantic validity and
finishes within its rank budget. This module also checks its returned
root row. The class-label oracle, Mal'tsev frame, and Type Partition
remain explicit hypotheses.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- Once the physical call stack is empty, the last returned row is
the semantic type at the empty prefix. -/
def IsExactPhysicalRootOutput
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (state : PhysicalTypeSearchState d) : Prop :=
  state.1.1 = [] →
    state.2.toFinset = prefixType support label []

/-- An exhausted entered singleton call returns its exact root type.
The pending-child branch cannot leave an empty stack. -/
private theorem entered_root_exact
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (support : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation support)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame support
      (fun tuple => List.ofFn tuple ∈ rows))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hvalid : IsValidPhysicalTypeSearchState
      default operation support label markers rows
        (([frame], cache), lastRow))
    (hentered : frame.1 = true)
    (hempty : ((physicalTypeEnteredStepProgram
      d default).run
        (([frame], cache), lastRow)).1.1 = []) :
    ((physicalTypeEnteredStepProgram
      d default).run
        (([frame], cache), lastRow)).2.toFinset =
      prefixType support label [] := by
  rcases hvalid with
    ⟨hcache, hclosed, _, haligned,
      hcached, hnonempty, hfresh,
      hdepth, _, _⟩
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
  cases hpending : frame.2.2.1 with
  | nil =>
      have hfinal :=
        physicalTypeStackFinalizeProgram_exact_invariants
          default operation hmalTsev support
          hpreserves label hpartition markers
          hlen rows hrows hframe frame []
          haligned cache hcache hclosed
          hcached hnonempty hfresh hentered
          hpending
      rw [physicalTypeEnteredStepProgram_run_final
        d default frame [] hpending cache lastRow]
      simpa only [hpre] using hfinal.1
  | cons value remaining =>
      rw [physicalTypeEnteredStepProgram_run_pending
        d default frame [] value remaining
          hpending cache lastRow] at hempty
      simp [physicalTypeStackScheduleChildProgram_run,
        hpending] at hempty

/-- A singleton unentered call can finish through a faithful cache
hit or a supported terminal insertion. Both physical returned rows
equal the semantic root type. -/
private theorem unentered_root_exact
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
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
        (([frame], cache), lastRow))
    (hempty : ((physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          (([frame], cache), lastRow))).1.1 = []) :
    ((physicalTypeUnenteredStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          (([frame], cache), lastRow))).2.toFinset =
      prefixType (support context)
        (label context) [] := by
  rcases hvalid with
    ⟨hcache, _, _, _, _, hnonempty,
      _, hdepth, _, _⟩
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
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
          markers rows frame [] cache).mp
            hhit
      obtain ⟨fullRow, hpair⟩ :=
        completedPrefixTypeQueryProgram_pair_of_hit_nonempty
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves markers hlen rows
          hrows hframe frame.2.1
          (hnonempty frame (by simp)) cache
          typeRow hquery
      obtain ⟨classId, hclass⟩ :=
        hnonempty frame (by simp)
      obtain ⟨target, _, htargetPre, _⟩ :=
        (mem_prefixType_iff
          (support context) (label context)
          frame.2.1 classId).1 hclass
      have hrowExact :=
        (partialPrefixTypeQueryProgram_hit_exact
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves hpartition
          markers hlen rows hrows hframe
          cache hcache frame.2.1 target
          htargetPre fullRow typeRow hpair).2.2.2
      rw [hpre] at hpair
      rw [physicalTypeUnenteredStepProgram_run_hit
        contextEncoding d default operation
        arity support label oracle context
        markers rows frame [] cache lastRow hhit]
      simpa only [physicalTypeStackHitReturnProgram_run,
        hpair, Option.getD_some, hpre] using hrowExact
  | false =>
      cases hterminal : branch.2.2 with
      | true =>
          have hpreLength : frame.2.1.length =
              arity context :=
            (physicalTypeStackTopQueryProgram_terminal_iff
              contextEncoding d default operation
              arity support label oracle context
              markers hlen rows frame [] cache).mp
                hterminal
          have hmiss :=
            (physicalTypeStackTopQueryProgram_miss_iff
              contextEncoding d default operation
              arity support label oracle context
              markers rows frame [] cache).mp
                hhit
          obtain ⟨classId, hclass⟩ :=
            hnonempty frame (by simp)
          obtain ⟨target, hsupported,
            htargetPre, _⟩ :=
            (mem_prefixType_iff
              (support context) (label context)
              frame.2.1 classId).1 hclass
          obtain ⟨fullRow, typeRow,
            updatedCache, hterminalResult,
            _, hrowExact, _, _⟩ :=
            physicalTerminalUpdateProgram_exact
              contextEncoding d default operation
              hmalTsev arity support label oracle
              context hpreserves hpartition
              markers hlen rows hrows hframe
              frame.2.1 hpreLength target
              hsupported htargetPre cache hcache
              hmiss
          rw [hpre] at hterminalResult
          rw [physicalTypeUnenteredStepProgram_run_terminal
            contextEncoding d default operation
            arity support label oracle context
            markers rows frame [] cache lastRow
            hhit hterminal]
          simpa only [physicalTypeStackTerminalReturnProgram_run,
            hterminalResult, hpre] using hrowExact
      | false =>
          rw [physicalTypeUnenteredStepProgram_run_enter
            contextEncoding d default operation
            arity support label oracle context
            markers rows frame [] cache lastRow
            hhit hterminal] at hempty
          simp [physicalTypeStackEnterFromFrameProgram_run]
            at hempty

/-- A single source-paid transition removes at most its top call.
Thus a call with a parent cannot finish the whole stack. -/
theorem physicalTypeSearchStepProgram_parent_remains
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
    (frame parent : PhysicalTypeStackFrame d)
    (tail : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d)) :
    ((physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((frame :: parent :: tail, cache),
            lastRow))).2.1.1 ≠ [] := by
  cases hentered : frame.1 with
  | true =>
      rw [physicalTypeSearchStepProgram_run_entered
        contextEncoding d default operation
        arity support label oracle context
        markers rows frame (parent :: tail)
        hentered cache lastRow]
      cases hpending : frame.2.2.1 with
      | nil =>
          simp [physicalTypeEnteredStepProgram_run_final,
            physicalTypeStackFinalizeProgram_run,
            physicalTypeStackReturnProgram_run,
            hpending]
      | cons value remaining =>
          rw [physicalTypeEnteredStepProgram_run_pending
            d default frame (parent :: tail)
            value remaining hpending cache lastRow]
          simp [physicalTypeStackScheduleChildProgram_run,
            hpending]
  | false =>
      rw [physicalTypeSearchStepProgram_run_unentered
        contextEncoding d default operation
        arity support label oracle context
        markers rows frame (parent :: tail)
        hentered cache lastRow]
      let branch :=
        (physicalTypeStackTopQueryProgram
          contextEncoding d default operation
          arity support label oracle).run
            ((context, ((markers, rows),
                frame :: parent :: tail)), cache)
      cases hhit : branch.2.1 with
      | true =>
          rw [physicalTypeUnenteredStepProgram_run_hit
            contextEncoding d default operation
            arity support label oracle context
            markers rows frame (parent :: tail)
            cache lastRow hhit]
          simp [physicalTypeStackHitReturnProgram_run,
            physicalTypeStackPopReturnProgram_run,
            physicalTypeStackReturnProgram_run]
      | false =>
          cases hterminal : branch.2.2 with
          | true =>
              rw [physicalTypeUnenteredStepProgram_run_terminal
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame (parent :: tail)
                cache lastRow hhit hterminal]
              simp [physicalTypeStackTerminalReturnProgram_run,
                physicalTypeStackPopReturnProgram_run,
                physicalTypeStackReturnProgram_run]
          | false =>
              rw [physicalTypeUnenteredStepProgram_run_enter
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame (parent :: tail)
                cache lastRow hhit hterminal]
              simp [physicalTypeStackEnterFromFrameProgram_run]

/-- A valid source-paid transition preserves exactness of the root
row whenever the call stack is finished. -/
theorem physicalTypeSearchStepProgram_preserves_rootExact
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
    (state : PhysicalTypeSearchState d)
    (hvalid : IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows state)
    (hroot : IsExactPhysicalRootOutput
      (support context) (label context) state) :
    IsExactPhysicalRootOutput
      (support context) (label context)
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            state)).2 := by
  rcases state with ⟨⟨stack, cache⟩,
    lastRow⟩
  intro hempty
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hroot rfl
  | cons frame rest =>
      cases rest with
      | nil =>
          cases hentered : frame.1 with
          | true =>
              rw [physicalTypeSearchStepProgram_run_entered
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame [] hentered
                cache lastRow] at hempty ⊢
              exact entered_root_exact default operation
                hmalTsev (support context)
                hpreserves (label context)
                hpartition markers hlen rows hrows
                hframe frame cache lastRow hvalid
                hentered hempty
          | false =>
              rw [physicalTypeSearchStepProgram_run_unentered
                contextEncoding d default operation
                arity support label oracle context
                markers rows frame [] hentered
                cache lastRow] at hempty ⊢
              exact unentered_root_exact
                contextEncoding d default operation
                hmalTsev arity support label oracle
                context hpreserves hpartition
                markers hlen rows hrows hframe
                frame cache lastRow hvalid hempty
      | cons parent tail =>
          exact False.elim
            ((physicalTypeSearchStepProgram_parent_remains
              contextEncoding d default operation
              arity support label oracle context
              markers rows frame parent tail
              cache lastRow) hempty)

/-- The actual initializer has exact root output in its already
finished empty-frame case. For a nonempty frame the root call is
pending, so the output condition is vacuous. -/
theorem physicalTypeInitialStateProgram_rootExact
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
    IsExactPhysicalRootOutput
      (support context) (label context)
      ((physicalTypeInitialStateProgram
        contextEncoding d).run
          (context, (markers, rows))).2 := by
  rw [physicalTypeInitialStateProgram_run]
  cases rows with
  | nil =>
      have hempty : ∀ tuple,
          ¬ support context tuple := by
        intro tuple htuple
        obtain ⟨witness, hwitness⟩ :=
          hframe.nonempty_of_nonempty tuple
            htuple
        simp at hwitness
      simp [IsExactPhysicalRootOutput,
        prefixType, hempty]
  | cons row rest =>
      simp [IsExactPhysicalRootOutput]

/-- Every prefix of the literal source-paid marker fold preserves
the exact-root-output condition. The source context and frame stay
fixed, while semantic validity supplies each step's
algebraic premises. -/
theorem physicalTypeSearchClient_stateAfter_rootExact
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
    (hroot : IsExactPhysicalRootOutput
      (support context) (label context)
        initialState)
    (consumed : List Unit) :
    IsExactPhysicalRootOutput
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
      change IsExactPhysicalRootOutput
        (support context) (label context)
          current.2 at ih
      change IsExactPhysicalRootOutput
        (support context) (label context)
          ((physicalTypeSearchStepProgram
            contextEncoding d default operation
            arity support label oracle).run
              current).2
      rcases current with ⟨source, mutable⟩
      simp only at hsource
      subst source
      exact physicalTypeSearchStepProgram_preserves_rootExact
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe mutable hvalid ih

/-- The complete physical action-marker fold from the actual
initializer carries the exact root row upon termination. -/
theorem physicalTypeSearchClient_initial_fold_rootExact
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
    IsExactPhysicalRootOutput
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
    physicalTypeInitialStateProgram_rootExact
      contextEncoding d arity support label
      context markers rows hframe
  simpa only [initial, actions,
    foldWords_eq_stateAfter,
    physicalTypeInitialStateProgram_run] using
    (physicalTypeSearchClient_stateAfter_rootExact
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe initial.2
      hvalid hroot actions)

end SymPlGH.Problem.CaiChen
