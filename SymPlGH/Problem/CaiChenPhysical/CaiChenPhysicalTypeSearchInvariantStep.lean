module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeUnenteredTerminalSemantics

/-!
# Full invariant closure for one physical type-search step

The hit, terminal miss, nonterminal entry, pending child, and
nonterminal finalization branches all preserve the same combined
physical search invariant. The mathematical resources are a supplied
Mal'tsev operation and frame, relation preservation, and Type
Partition; the costed class-label oracle remains explicit.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The semantic part of the mutable physical search invariant. -/
def HasPhysicalTypeSearchSemantics
    {d n : ℕ}
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (state : PhysicalTypeSearchState d) : Prop :=
  IsFaithfulPhysicalTypeCache
      support label state.1.2 ∧
  IsSuccessorClosedTypeList
      support label
        (physicalKnownTypes state.1.2) ∧
  IsAlignedPhysicalTypeStack
      support label
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        state.1.1 ∧
  ArePhysicalReturnedRowsCached
      (n := n) state.1.2 state.1.1 ∧
  ArePhysicalStackPrefixesNonempty
      support label state.1.1 ∧
  ArePhysicalEnteredFramesFresh
      support label state.1.2
        state.1.1

/-- The unentered controller preserves the semantic invariant on
all three possible query-tag outcomes. -/
theorem physicalTypeUnenteredStepProgram_preserves_semantics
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
    (hsemantic : HasPhysicalTypeSearchSemantics
      default operation (support context)
      (label context) markers rows
        ((frame :: rest, cache), lastRow)) :
    HasPhysicalTypeSearchSemantics
      default operation (support context)
      (label context) markers rows
      ((physicalTypeUnenteredStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            ((frame :: rest, cache),
              lastRow))) := by
  rcases hsemantic with
    ⟨hcache, hclosed, haligned, hcached,
      hnonempty, hfresh⟩
  let branch :=
    (physicalTypeStackTopQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows),
            frame :: rest)), cache)
  cases hhit : branch.2.1 with
  | true =>
      exact physicalTypeUnenteredStepProgram_hit_preserves_semantics
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe frame rest
        cache lastRow hcache hclosed
        haligned hcached hnonempty hfresh
        hhit
  | false =>
      cases hterminal : branch.2.2 with
      | true =>
          exact physicalTypeUnenteredStepProgram_terminal_preserves_semantics
            contextEncoding d default operation
            hmalTsev arity support label oracle
            context hpreserves hpartition
            markers hlen rows hrows hframe
            frame rest cache lastRow
            hcache hclosed haligned hcached
            hnonempty hfresh hhit hterminal
      | false =>
          exact physicalTypeUnenteredStepProgram_enter_preserves_semantics
            contextEncoding d default operation
            hmalTsev arity support label oracle
            context hpreserves hpartition
            markers hlen rows hrows hframe
            frame rest cache lastRow hstack
            hcache hclosed haligned hcached
            hnonempty hfresh hhit hterminal

/-- The complete source-paid controller preserves the semantic
invariant. The empty stack stays fixed; the top flag chooses the
checked entered or unentered branch. -/
theorem physicalTypeSearchStepProgram_preserves_semantics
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
    (hstack : IsBoundedPhysicalTypeStack
      d (arity context) state.1.1)
    (hsemantic : HasPhysicalTypeSearchSemantics
      default operation (support context)
      (label context) markers rows state) :
    HasPhysicalTypeSearchSemantics
      default operation (support context)
      (label context) markers rows
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            state)).2 := by
  rcases state with ⟨⟨stack, cache⟩,
    lastRow⟩
  cases stack with
  | nil =>
      simpa only [physicalTypeSearchStepProgram_run_empty]
        using hsemantic
  | cons frame rest =>
      cases hentered : frame.1 with
      | true =>
          rw [physicalTypeSearchStepProgram_run_entered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          rcases hsemantic with
            ⟨hcache, hclosed, haligned,
              hcached, hnonempty, hfresh⟩
          exact physicalTypeEnteredStepProgram_preserves_semantics
            default operation hmalTsev
              (support context) hpreserves
              (label context) hpartition
              markers hlen rows hrows hframe
              frame rest hentered cache lastRow
              hcache hclosed haligned hcached
              hnonempty hfresh
      | false =>
          rw [physicalTypeSearchStepProgram_run_unentered
            contextEncoding d default operation
              arity support label oracle context
                markers rows frame rest hentered
                  cache lastRow]
          exact physicalTypeUnenteredStepProgram_preserves_semantics
            contextEncoding d default operation
              hmalTsev arity support label
              oracle context hpreserves
              hpartition markers hlen rows
              hrows hframe frame rest cache
              lastRow hstack hsemantic

/-- Under the explicit algebraic, frame, and label-oracle resources,
the actual physical search step preserves the entire checked
+semantic and size invariant. -/
theorem physicalTypeSearchStepProgram_preserves_valid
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
      (label context) markers rows state) :
    IsValidPhysicalTypeSearchState
      default operation (support context)
      (label context) markers rows
      ((physicalTypeSearchStepProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, (markers, rows)),
            state)).2 := by
  rcases state with ⟨⟨stack, cache⟩,
    lastRow⟩
  rcases hvalid with
    ⟨hcache, hclosed, hstack, haligned,
      hcached, hnonempty, hfresh, hdepth,
      hnonterminal, hlast⟩
  let result :=
    (physicalTypeSearchStepProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, (markers, rows)),
          ((stack, cache), lastRow))
  have hsemantic :
      HasPhysicalTypeSearchSemantics
        default operation (support context)
        (label context) markers rows
          result.2 :=
    physicalTypeSearchStepProgram_preserves_semantics
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves hpartition markers
      hlen rows hrows hframe
      ((stack, cache), lastRow)
      hstack
      ⟨hcache, hclosed, haligned,
        hcached, hnonempty, hfresh⟩
  have hbounded :
      IsBoundedPhysicalTypeStack
        d (arity context) result.2.1.1 :=
    physicalTypeSearchStepProgram_preserves_bounded
      contextEncoding d default operation
      arity support label oracle context
      markers rows stack cache lastRow
      hstack hcache haligned hdepth
      hnonterminal
  have hdepth' :
      IsDepthExactPhysicalTypeStack
        result.2.1.1 :=
    physicalTypeSearchStepProgram_preserves_depthExact
      contextEncoding d default operation
      arity support label oracle context
      markers rows stack cache lastRow
      haligned hdepth
  have hnonterminal' :
      AreEnteredPhysicalFramesNonterminal
        (arity context) result.2.1.1 :=
    physicalTypeSearchStepProgram_preserves_nonterminal
      contextEncoding d default operation
      arity support label oracle context
      markers hlen rows stack cache lastRow
      hstack hnonterminal
  have hlast' : result.2.2.Nodup :=
    physicalTypeSearchStepProgram_preserves_lastRow_nodup
      contextEncoding d default operation
      arity support label oracle context
      markers rows stack cache lastRow
      hlast hstack hcache
  rcases hsemantic with
    ⟨hcache', hclosed', haligned',
      hcached', hnonempty', hfresh'⟩
  exact ⟨hcache', hclosed', hbounded,
    haligned', hcached', hnonempty',
    hfresh', hdepth', hnonterminal',
      hlast'⟩

end SymPlGH.Problem.CaiChen
