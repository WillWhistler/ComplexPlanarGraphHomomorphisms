module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeUnenteredHitSemantics

/-!
# Semantic invariants on a source-paid terminal cache miss

The true terminal tag identifies a full prefix under the supplied
marker arity. A nonempty prefix gives its supported tuple, and the
false hit tag is the exact prefix-cache miss premise. The
terminal-update theorem inserts one genuine singleton type. The
root and active-parent returns both preserve the semantic stack
invariants.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A physical terminal-miss transition preserves faithful/closed
cache, alignment, cached rows, nonempty prefixes, and freshness. -/
theorem physicalTypeUnenteredStepProgram_terminal_preserves_semantics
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
    (hmissTag :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.1 =
            false)
    (hterminalTag :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.2 =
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
  have hpreLength : frame.2.1.length =
      arity context :=
    (physicalTypeStackTopQueryProgram_terminal_iff
      contextEncoding d default operation
      arity support label oracle context
      markers hlen rows frame rest cache).mp
        hterminalTag
  have hmiss :=
    (physicalTypeStackTopQueryProgram_miss_iff
      contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache).mp
        hmissTag
  obtain ⟨classId, hclass⟩ :=
    hnonempty frame (by simp)
  obtain ⟨target, hsupported,
    htargetPre, _⟩ :=
    (mem_prefixType_iff
      (support context) (label context)
      frame.2.1 classId).1 hclass
  let nextValues : List (Fin d) →
      List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hindex : frame.2.1.length <
      cache.length := by
    rw [hcache.1, hpreLength]
    omega
  rw [physicalTypeUnenteredStepProgram_run_terminal
    contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache lastRow
        hmissTag hterminalTag]
  cases rest with
  | nil =>
      obtain ⟨fullRow, typeRow, updatedCache,
        hterminal, _, _, hfaithful, _⟩ :=
        physicalTerminalUpdateProgram_exact
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves hpartition markers
          hlen rows hrows hframe frame.2.1
          hpreLength target hsupported
          htargetPre cache hcache hmiss
      have hclosed' :=
        physicalTerminalUpdateProgram_preserves_closed
          contextEncoding d default operation
          arity support label oracle context
          markers rows frame.2.1 hpreLength
          cache hcache hclosed
      rw [hterminal] at hclosed'
      simp only [physicalTypeStackTerminalReturnProgram_run,
        hterminal]
      refine ⟨hfaithful, hclosed', ?_, ?_, ?_, ?_⟩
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
      have htermExact :=
        physicalTypeStackTerminalReturnProgram_exact_closed
          contextEncoding d default operation
          hmalTsev arity support label oracle
          context hpreserves hpartition markers
          hlen rows hrows hframe frame.2.1
          hpreLength target hsupported
          htargetPre cache hcache hclosed
          hmiss frame parent tail rfl
          nextValues haligned hcached
      have hnonempty' :=
        physicalTypeStackPopReturnProgram_preserves_nonempty
          (support context) (label context)
          (frame :: parent :: tail)
          (((physicalTerminalUpdateProgram
            contextEncoding d default operation
            arity support label oracle).run
              ((context,
                  ((markers, rows),
                    frame.2.1)), cache)).1.2)
          hnonempty
      have hfresh' :=
        physicalTypeStackTerminalReturnProgram_preserves_fresh
          contextEncoding d default operation
          arity support label oracle context
          markers rows frame.2.1 frame
          (parent :: tail) rfl nextValues
          haligned cache hfresh hindex
      exact ⟨htermExact.2.1,
        htermExact.2.2.1,
        htermExact.2.2.2.2.1,
        htermExact.2.2.2.2.2,
        by simpa only [physicalTypeStackTerminalReturnProgram_run]
          using hnonempty',
        hfresh'⟩

end SymPlGH.Problem.CaiChen
