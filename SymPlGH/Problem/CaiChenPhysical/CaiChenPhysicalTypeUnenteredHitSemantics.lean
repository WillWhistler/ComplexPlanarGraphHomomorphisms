module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeUnenteredEntrySemantics

/-!
# Semantic invariants on a source-paid cache hit

A true top-query hit supplies a cached row. Nonempty prefix support
and the supplied Mal'tsev frame supply an actual full extension, so
the partial-cache hit theorem proves the row exact without
assuming the whole cache is complete. The root return is handled
separately from return into an active parent.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The physical unentered hit branch preserves faithful/closed
cache, alignment, cached rows, nonempty prefixes, and freshness. -/
theorem physicalTypeUnenteredStepProgram_hit_preserves_semantics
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
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context)
        cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (haligned : IsAlignedPhysicalTypeStack
      (support context) (label context)
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest))
    (hcached : ArePhysicalReturnedRowsCached
      (n := arity context) cache
        (frame :: rest))
    (hnonempty : ArePhysicalStackPrefixesNonempty
      (support context) (label context)
        (frame :: rest))
    (hfresh : ArePhysicalEnteredFramesFresh
      (support context) (label context)
        cache (frame :: rest))
    (hhitTag :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.1 =
            true) :
    let result :=
      (physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache),
              lastRow))
    IsFaithfulPhysicalTypeCache
      (support context) (label context)
        result.1.2 ∧
    IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes result.1.2) ∧
    IsAlignedPhysicalTypeStack
      (support context) (label context)
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        result.1.1 ∧
    ArePhysicalReturnedRowsCached
      (n := arity context) result.1.2
        result.1.1 ∧
    ArePhysicalStackPrefixesNonempty
      (support context) (label context)
        result.1.1 ∧
    ArePhysicalEnteredFramesFresh
      (support context) (label context)
        result.1.2 result.1.1 := by
  obtain ⟨typeRow, hquery⟩ :=
    (physicalTypeStackTopQueryProgram_hit_iff
      contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache).mp
        hhitTag
  obtain ⟨fullRow, hqueryPair⟩ :=
    completedPrefixTypeQueryProgram_pair_of_hit_nonempty
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves markers hlen rows
      hrows hframe frame.2.1
      (hnonempty frame (by simp)) cache
      typeRow hquery
  let nextValues : List (Fin d) →
      List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  rw [physicalTypeUnenteredStepProgram_run_hit
    contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache lastRow
        hhitTag]
  cases rest with
  | nil =>
      simp only [physicalTypeStackHitReturnProgram_run,
        hqueryPair, Option.getD_some]
      refine ⟨hcache, hclosed, ?_, ?_, ?_, ?_⟩
      · simp [physicalTypeStackPopReturnProgram_run,
          physicalTypeStackReturnProgram_run,
          IsAlignedPhysicalTypeStack,
          IsAlignedPhysicalTypeStackFrom]
      · simp [physicalTypeStackPopReturnProgram_run,
          physicalTypeStackReturnProgram_run,
          ArePhysicalReturnedRowsCached]
      · simp [physicalTypeStackPopReturnProgram_run,
          physicalTypeStackReturnProgram_run,
          ArePhysicalStackPrefixesNonempty]
      · simp [physicalTypeStackPopReturnProgram_run,
          physicalTypeStackReturnProgram_run,
          ArePhysicalEnteredFramesFresh]
  | cons parent tail =>
      have hhitExact :=
        physicalTypeStackHitReturnProgram_exact_closed
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves hpartition markers
          hlen rows hrows hframe frame.2.1
          (hnonempty frame (by simp)) cache
          hcache hclosed frame parent tail rfl
          nextValues haligned hcached fullRow
          typeRow hqueryPair
      have hnonempty' :=
        physicalTypeStackPopReturnProgram_preserves_nonempty
          (support context) (label context)
          (frame :: parent :: tail) typeRow
          hnonempty
      have hfresh' :=
        physicalTypeStackPopReturnProgram_preserves_fresh
          (support context) (label context)
          cache (frame :: parent :: tail)
          typeRow hfresh
      simp only [physicalTypeStackHitReturnProgram_run,
        hqueryPair, Option.getD_some]
        at hhitExact ⊢
      exact ⟨hhitExact.2.1,
        hhitExact.2.2.1,
        hhitExact.2.2.2.2.1,
        hhitExact.2.2.2.2.2,
        hnonempty', hfresh'⟩

end SymPlGH.Problem.CaiChen
