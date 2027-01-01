module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeBudgetedInvariant
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackCachedRowsPush

/-!
# Semantic invariant across entered type-search transitions

An entered frame either schedules one pending child or closes its
exhausted type. Scheduling preserves the cache and transports the
alignment, cached-row, support, and freshness invariants. Closing
uses the exact nonterminal finalization theorem. The
source frame, Mal'tsev operation, relation preservation, and type
partition remain explicit mathematical resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The entered costed controller preserves the semantic cache and
stack invariants under the supplied frame and relation hypotheses.
Its structural size and depth invariants are proved separately. -/
theorem physicalTypeEnteredStepProgram_preserves_semantics
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (support : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation support)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (markers : List Unit)
    (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = n)
    (hframe : MalTsevFrame support
      (fun tuple => List.ofFn tuple ∈ rows))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (hentered : frame.1 = true)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes cache))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (frame :: rest))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (frame :: rest)) :
    let result :=
      (physicalTypeEnteredStepProgram
        d default).run
          ((frame :: rest, cache),
            lastRow)
    IsFaithfulPhysicalTypeCache
      support label result.1.2 ∧
    IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes result.1.2) ∧
    IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        result.1.1 ∧
    ArePhysicalReturnedRowsCached
      (n := n) result.1.2
        result.1.1 ∧
    ArePhysicalStackPrefixesNonempty
      support label result.1.1 ∧
    ArePhysicalEnteredFramesFresh
      support label result.1.2
        result.1.1 := by
  cases hpending : frame.2.2.1 with
  | nil =>
      have hfinal :=
        physicalTypeStackFinalizeProgram_exact_invariants
          default operation hmalTsev support
          hpreserves label hpartition markers
          hlen rows hrows hframe frame rest
          haligned cache hcache hclosed
          hcached hnonempty hfresh hentered
          hpending
      rw [physicalTypeEnteredStepProgram_run_final
        d default frame rest hpending cache
          lastRow]
      exact ⟨hfinal.2.1, hfinal.2.2.1,
        hfinal.2.2.2.2.1,
        hfinal.2.2.2.2.2.1,
        hfinal.2.2.2.2.2.2.1,
        hfinal.2.2.2.2.2.2.2⟩
  | cons value remaining =>
      rw [physicalTypeEnteredStepProgram_run_pending
        d default frame rest value remaining
          hpending cache lastRow]
      have hprefix : frame.2.1.length < n :=
        (hcached frame (by simp) hentered).1
      exact ⟨hcache, hclosed,
        physicalTypeStackScheduleChildProgram_preserves_alignment
          support label _ default frame rest
            haligned hentered value remaining
              hpending,
        physicalTypeStackScheduleChildProgram_preserves_cachedRows
          cache default (frame :: rest)
            hcached,
        physicalTypeStackScheduleChildProgram_preserves_nonempty
          default operation hmalTsev support
          hpreserves label markers hlen rows
          hrows hframe frame rest haligned
          hnonempty hentered hprefix,
        physicalTypeStackScheduleChildProgram_preserves_fresh
          support label default cache
            frame rest hfresh⟩

end SymPlGH.Problem.CaiChen
