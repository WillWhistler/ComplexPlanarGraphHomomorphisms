module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeTopQueryFacts
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackFreshEntry

/-!
# Semantic invariants on a nonterminal source-paid cache miss

The controller's false hit tag is an actual prefix-cache miss, so
entry establishes freshness of the newly entered frame. Its false
terminal tag, the declared marker arity, and the bounded top prefix
show that the source-paid scanner is called only at a nonterminal
prefix. The other semantic stack invariants are transported by the
physical entry lemmas.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The actual unentered nonterminal-miss branch preserves all
semantic cache and stack invariants. -/
theorem physicalTypeUnenteredStepProgram_enter_preserves_semantics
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
    (hstack : IsBoundedPhysicalTypeStack
      d (arity context) (frame :: rest))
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
    (hnonterminalTag :
      ((physicalTypeStackTopQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context,
              ((markers, rows),
                frame :: rest)), cache)).2.2 =
            false) :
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
  have hmiss :=
    (physicalTypeStackTopQueryProgram_miss_iff
      contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache).mp
        hmissTag
  have hnotEq : frame.2.1.length ≠
      arity context := by
    intro heq
    have htag :=
      (physicalTypeStackTopQueryProgram_terminal_iff
        contextEncoding d default operation
        arity support label oracle context
        markers hlen rows frame rest cache).mpr
          heq
    rw [hnonterminalTag] at htag
    cases htag
  have hprefix : frame.2.1.length <
      arity context := by
    have hle := (hstack.2 frame (by simp)).1
    omega
  rw [physicalTypeUnenteredStepProgram_run_enter
    contextEncoding d default operation
      arity support label oracle context
      markers rows frame rest cache lastRow
        hmissTag hnonterminalTag]
  exact ⟨hcache, hclosed,
    physicalTypeStackEnterFromFrameProgram_preserves_alignment
      default operation (support context)
      (label context) markers rows frame
        rest haligned,
    physicalTypeStackEnterFromFrameProgram_preserves_cachedRows
      default operation markers rows cache
        frame rest hcached hprefix,
    physicalTypeStackEnterFromFrameProgram_preserves_nonempty
      default operation (support context)
      (label context) markers rows frame
        rest hnonempty,
    physicalTypeStackEnterFromFrameProgram_preserves_fresh_of_miss
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe frame rest
      (hnonempty frame (by simp)) cache
      hcache hfresh hmiss⟩

end SymPlGH.Problem.CaiChen
