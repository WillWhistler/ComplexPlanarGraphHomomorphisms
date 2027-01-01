module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFinalizeSemantics
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackSupported
public import SymPlGH.Problem.CaiChen.CaiChenPrefixCacheQueryProgram
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFresh

/-!
# Closing a physical type-search frame using the supplied scanner

The nonterminal finalization theorem takes scanner coverage as a
local hypothesis. For the actual source-paid scanner,
that coverage follows from the supplied Mal'tsev frame and a
nonempty current prefix type. This module makes that dependency
explicit at the cache-update boundary.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core

/-- A completed nonterminal frame built using the source-paid
scanner inserts the exact parent type, preserves cache faithfulness
and successor closure, and increases the physical row count by one.
The true cache miss remains an explicit premise. -/
theorem physicalTypeStackFinalizeProgram_exact_closed_of_frame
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
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (hnew : ∀ cached ∈
      cache[frame.2.1.length]?.getD [],
      Disjoint
        (prefixType support label frame.2.1)
        cached.toFinset) :
    let updated :=
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.2
    IsFaithfulPhysicalTypeCache
      support label updated ∧
    IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes updated) ∧
    updated.flatten.length =
      cache.flatten.length + 1 := by
  have hpreLength :=
    (hcached frame (by simp) hentered).1
  have hnonemptyPre :=
    hnonempty frame (by simp)
  have hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), frame.2.1) := by
    intro value hchild
    exact
      (physicalPinnedNextValuesProgram_childTypes_of_nonempty
        default operation hmalTsev support
        hpreserves label markers hlen rows
        hrows hframe frame.2.1 hpreLength
        hnonemptyPre value).2 hchild
  exact alignedPhysicalTypeStack_finalize_cache_exact_closed
    support label hpartition _ frame rest
      haligned cache hcache hclosed hcached
        hentered hpending hscanner
          hnonemptyPre hnew

/-- The maintained freshness invariant is sufficient at finalization
even after descendant calls have inserted new deeper-level types.
It supplies exactly the new-parent disjointness needed by the
physical cache update. -/
theorem physicalTypeStackFinalizeProgram_exact_closed_of_fresh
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
    let updated :=
      ((physicalTypeStackFinalizeProgram d).run
        (frame :: rest, cache)).2.2
    IsFaithfulPhysicalTypeCache
      support label updated ∧
    IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes updated) ∧
    updated.flatten.length =
      cache.flatten.length + 1 := by
  have hnew : ∀ cached ∈
      cache[frame.2.1.length]?.getD [],
      Disjoint
        (prefixType support label frame.2.1)
        cached.toFinset := by
    intro cached hcachedRow
    apply hfresh frame (by simp) hentered
    simp only [physicalKnownTypesAt,
      List.mem_toFinset, List.mem_map]
    exact ⟨cached, hcachedRow, rfl⟩
  exact physicalTypeStackFinalizeProgram_exact_closed_of_frame
    default operation hmalTsev support
      hpreserves label hpartition markers
      hlen rows hrows hframe frame rest
      haligned cache hcache hclosed hcached
      hnonempty hentered hpending hnew

end SymPlGH.Problem.CaiChen
