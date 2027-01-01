module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFinalizeFromFrame
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFreshInsert

/-!
# Complete conditional nonterminal finalization contract

An exhausted entered frame can be closed using only the supplied
Mal'tsev source frame and maintained stack/cache invariants. Its
physical return row is the exact prefix type; insertion preserves
faithfulness, successor closure, and freshness of entered ancestors.
The theorem applies to both root and nonroot calls.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- Closing an exhausted nonterminal miss yields one exact new type
record and preserves the semantic stack invariants needed by the
remaining recursive calls. -/
theorem physicalTypeStackFinalizeProgram_exact_invariants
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
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame support
      (fun tuple => List.ofFn tuple ∈ rows))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (haligned : IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (hclosed : IsSuccessorClosedTypeList
      support label (physicalKnownTypes cache))
    (hcached : ArePhysicalReturnedRowsCached
      (n := n) cache (frame :: rest))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      support label (frame :: rest))
    (hfresh : ArePhysicalEnteredFramesFresh
      support label cache (frame :: rest))
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = []) :
    let result :=
      (physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)
    result.1.toFinset =
        prefixType support label frame.2.1 ∧
    IsFaithfulPhysicalTypeCache
      support label result.2.2 ∧
    IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes result.2.2) ∧
    result.2.2.flatten.length =
      cache.flatten.length + 1 ∧
    IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        result.2.1 ∧
    ArePhysicalReturnedRowsCached
      (n := n) result.2.2 result.2.1 ∧
    ArePhysicalStackPrefixesNonempty
      support label result.2.1 ∧
    ArePhysicalEnteredFramesFresh
      support label result.2.2
        result.2.1 := by
  let nextValues : List (Fin d) →
      List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hlenPre :=
    (hcached frame (by simp) hentered).1
  have hnonemptyPre :=
    hnonempty frame (by simp)
  have hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈ nextValues frame.2.1 := by
    intro value hchild
    exact
      (physicalPinnedNextValuesProgram_childTypes_of_nonempty
        default operation hmalTsev support
        hpreserves label markers hlen rows
        hrows hframe frame.2.1 hlenPre
        hnonemptyPre value).2 hchild
  have hrowExact :=
    alignedPhysicalTypeStack_final_row_exact
      support label nextValues frame rest
      haligned hentered hpending
        hlenPre hscanner
  have hcacheClosed :=
    physicalTypeStackFinalizeProgram_exact_closed_of_fresh
      default operation hmalTsev support
      hpreserves label hpartition markers
      hlen rows hrows hframe frame rest
      haligned cache hcache hclosed hcached
      hnonempty hfresh hentered hpending
  have hindex : frame.2.1.length <
      cache.length := by
    rw [hcache.1]
    omega
  have haligned' : IsAlignedPhysicalTypeStack
      support label nextValues
        ((physicalTypeStackFinalizeProgram
          d).run
            (frame :: rest, cache)).2.1 := by
    cases rest with
    | nil =>
        simp [physicalTypeStackFinalizeProgram_run,
          physicalTypeStackReturnProgram_run,
          IsAlignedPhysicalTypeStack,
          IsAlignedPhysicalTypeStackFrom]
    | cons parent tail =>
        have hreturn :=
          physicalTypeStackPopReturnProgram_preserves_alignment
            support label nextValues frame
            parent tail haligned
            ((typeUnionProgram d).run
              frame.2.2.2) hrowExact
        simpa [physicalTypeStackFinalizeProgram_run,
          physicalTypeStackPopReturnProgram_run]
          using hreturn
  have hcached' : ArePhysicalReturnedRowsCached
      (n := n)
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.2
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.1 := by
    cases rest with
    | nil =>
        simp [physicalTypeStackFinalizeProgram_run,
          physicalTypeStackReturnProgram_run,
          ArePhysicalReturnedRowsCached]
    | cons parent tail =>
        exact physicalTypeStackFinalizeProgram_preserves_cachedRows
          support label nextValues frame
            parent tail haligned cache
              hcached hindex
  have hnonempty' :=
    physicalTypeStackFinalizeProgram_preserves_nonempty
      support label frame rest cache
        hnonempty
  have hfresh' :=
    physicalTypeStackFinalizeProgram_preserves_fresh
      support label nextValues frame rest
      haligned cache hfresh hindex
  simp only [physicalTypeStackFinalizeProgram_run]
    at hcacheClosed hrowExact
  exact ⟨hrowExact, hcacheClosed.1,
    hcacheClosed.2.1, hcacheClosed.2.2,
    haligned', hcached', hnonempty',
      hfresh'⟩

end SymPlGH.Problem.CaiChen
