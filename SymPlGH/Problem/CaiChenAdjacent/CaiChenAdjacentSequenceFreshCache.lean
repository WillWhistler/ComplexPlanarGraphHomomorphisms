module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceClassBridge
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSwapFreshCache

/-!
# A fresh physical type cache after a sequence of adjacent swaps

The capped frame writer and the composite class-label oracle feed the
generic budgeted physical type search. The moved-order Type Partition
is an explicit hypothesis. The cache is built from the final frame,
not reused from an earlier coordinate order.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The checked multi-swap frame and the composite costed label oracle
provide a faithful, complete fresh physical cache under Type Partition
for the final coordinate order. -/
theorem adjacentCappedSequence_freshCache
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext Context) d)
    (context : Context)
    (hpreserves : PreservesRelation operation (support context))
    (markers : List Unit) (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (positions : List
      (Fin (arity context) × Fin (arity context)))
    (hvalid : AdjacentSwapSequenceValid positions)
    (hpartition : IsPrefixTypePartition
      (AdjacentSwapRelationSequence (support context) positions)
      (fun tuple => label context
        (inverseTypedSwapSequence positions tuple))) :
    let movedContext : NumericSwapSequenceContext Context :=
      (context, positions.map fun pair =>
        (pair.1.val, pair.2.val))
    let finalRows :=
      (adjacentCompressedCappedSequenceProgram d default operation).run
        ((markers, rows), positions.map fun pair => pair.1.val)
    let initial :=
      (physicalTypeInitialStateProgram
        (numericSwapSequenceContextEncoding contextEncoding) d).run
          (movedContext, (markers, finalRows.2))
    let result :=
      (physicalTypeBudgetedSearchProgram
        (numericSwapSequenceContextEncoding contextEncoding)
        d default operation
        (numericSwapSequenceArity arity)
        (NumericSwapSequenceSupport d default arity support)
        (numericSwapSequenceLabel d default arity label)
        (numericSwapSequenceClassLabelOracle
          contextEncoding d default arity support label oracle)
        reset).run initial
    IsFaithfulPhysicalTypeCache
      (AdjacentSwapRelationSequence (support context) positions)
      (fun tuple => label context
        (inverseTypedSwapSequence positions tuple))
      result.2.2.1.2 ∧
    ∀ level : Fin (arity context + 1),
      physicalKnownTypes result.2.2.1.2 level =
        levelTypes
          (AdjacentSwapRelationSequence (support context) positions)
          (fun tuple => label context
            (inverseTypedSwapSequence positions tuple)) level.val := by
  let movedContext : NumericSwapSequenceContext Context :=
    (context, positions.map fun pair =>
      (pair.1.val, pair.2.val))
  let finalRows :=
    (adjacentCompressedCappedSequenceProgram d default operation).run
      ((markers, rows), positions.map fun pair => pair.1.val)
  let C := numericSwapSequenceContextEncoding contextEncoding
  let movedSupport := NumericSwapSequenceSupport
    d default arity support
  let movedLabel := numericSwapSequenceLabel
    d default arity label
  let movedOracle := numericSwapSequenceClassLabelOracle
    contextEncoding d default arity support label oracle
  have hsupportEq : movedSupport movedContext =
      AdjacentSwapRelationSequence
        (support context) positions := by
    funext tuple
    exact propext (numericSwapSequenceSupport_of_valid
      d default arity support context positions tuple)
  have hlabelEq : movedLabel movedContext =
      (fun tuple => label context
        (inverseTypedSwapSequence positions tuple)) := by
    funext tuple
    exact numericSwapSequenceLabel_of_valid
      d default arity label context positions tuple
  have hpresMoved : PreservesRelation operation
      (movedSupport movedContext) := by
    rw [hsupportEq]
    exact adjacentSwapRelationSequence_preserved
      operation (support context) hpreserves positions
  have hpartitionMoved : IsPrefixTypePartition
      (movedSupport movedContext) (movedLabel movedContext) := by
    rw [hsupportEq, hlabelEq]
    exact hpartition
  have hbridge := adjacentCappedSequence_classLabel_frame
    contextEncoding d default arity support label oracle
    operation hmalTsev context hpreserves
    markers hlen rows hrows hframe positions hvalid
  have hframeMoved : MalTsevFrame
      (movedSupport movedContext)
      (fun tuple => List.ofFn tuple ∈ finalRows.2) :=
    hbridge.2.1
  have hrowsMoved : ∀ row ∈ finalRows.2,
      row.length = arity context :=
    hbridge.2.2.2.1
  have hfaithful :=
    physicalTypeBudgetedSearchProgram_initial_cache_faithful
      C d default operation hmalTsev
      (numericSwapSequenceArity arity)
      movedSupport movedLabel movedOracle reset
      movedContext hpresMoved hpartitionMoved
      markers hlen finalRows.2 hrowsMoved hframeMoved
  have hcomplete :=
    physicalTypeBudgetedSearchProgram_initial_cache_complete
      C d default operation hmalTsev
      (numericSwapSequenceArity arity)
      movedSupport movedLabel movedOracle reset
      movedContext hpresMoved hpartitionMoved
      markers hlen finalRows.2 hrowsMoved hframeMoved
  constructor
  · simpa only [movedContext, finalRows, movedSupport,
      movedLabel, movedOracle, C, hsupportEq, hlabelEq] using
      hfaithful
  · simpa only [movedContext, finalRows, movedSupport,
      movedLabel, movedOracle, C, hsupportEq, hlabelEq] using
      hcomplete

end SymPlGH.Problem.CaiChen
