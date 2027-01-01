module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceFreshCache
public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeUnaryFrame

/-!
# Class representatives from a freshly permuted type cache

The checked capped frame, composite class-label oracle, and fresh
physical type cache supply all inputs of the first-coordinate
class-representative theorem. Type Partition for the moved order and
the original costed class-label oracle remain explicit resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A member of a class in the final coordinate order has a physically
printed representative of that class with the same first coordinate.
The representative's inverse-transformed tuple belongs to the
original support and carries the original class label. -/
theorem adjacentCappedSequence_classRepresentative_firstWitness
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
    (hpositive : 0 < arity context)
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
        (inverseTypedSwapSequence positions tuple)))
    (classId : Fin d)
    (target : Fin (arity context) → Fin d)
    (htarget :
      AdjacentSwapRelationSequence
        (support context) positions target ∧
      label context
        (inverseTypedSwapSequence positions target) = classId) :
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
    let cache := result.2.2.1.2
    ∃ representative : Fin (arity context) → Fin d,
      List.ofFn representative ∈
        (classRepresentativeRowProgram
          (numericSwapSequenceContextEncoding contextEncoding)
          d default operation
          (numericSwapSequenceArity arity)
          (NumericSwapSequenceSupport d default arity support)
          (numericSwapSequenceLabel d default arity label)
          (numericSwapSequenceClassLabelOracle
            contextEncoding d default arity support label oracle)).run
              ((movedContext, ((markers, finalRows.2), cache)), classId) ∧
      support context
        (inverseTypedSwapSequence positions representative) ∧
      label context
        (inverseTypedSwapSequence positions representative) = classId ∧
      representative ⟨0, hpositive⟩ =
        target ⟨0, hpositive⟩ := by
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
  let initial :=
    (physicalTypeInitialStateProgram C d).run
      (movedContext, (markers, finalRows.2))
  let result :=
    (physicalTypeBudgetedSearchProgram
      C d default operation
      (numericSwapSequenceArity arity)
      movedSupport movedLabel movedOracle reset).run initial
  let cache := result.2.2.1.2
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
  have hcacheResult := adjacentCappedSequence_freshCache
    contextEncoding d default operation hmalTsev
    arity support label oracle reset context hpreserves
    markers hlen rows hrows hframe positions hvalid hpartition
  have hcacheMoved : IsFaithfulPhysicalTypeCache
      (movedSupport movedContext) (movedLabel movedContext)
      cache := by
    rw [hsupportEq, hlabelEq]
    exact hcacheResult.1
  have hcompleteMoved :
      ∀ level : Fin (arity context + 1),
        physicalKnownTypes cache level =
          levelTypes (movedSupport movedContext)
            (movedLabel movedContext) level.val := by
    intro level
    rw [hsupportEq, hlabelEq]
    exact hcacheResult.2 level
  have hclosed : IsSuccessorClosedTypeList
      (movedSupport movedContext) (movedLabel movedContext)
      (physicalKnownTypes cache) := by
    intro level parent hparent child hchild hsubset
    rw [hcompleteMoved level.succ]
    exact hchild
  have hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ (arity context)⟩ =
        levelTypes (movedSupport movedContext)
          (movedLabel movedContext) 0 :=
    hcompleteMoved ⟨0, Nat.zero_lt_succ (arity context)⟩
  have htargetMoved : LabelledClassFiber
      (movedSupport movedContext) (movedLabel movedContext)
      classId target := by
    simpa only [LabelledClassFiber, hsupportEq, hlabelEq] using htarget
  obtain ⟨representative, hmember, hfiber, hfirst⟩ :=
    classRepresentativeRowProgram_firstWitness
      C d default operation hmalTsev
      (numericSwapSequenceArity arity)
      movedSupport movedLabel movedOracle movedContext
      hpositive hpresMoved hpartitionMoved
      markers hlen finalRows.2 hrowsMoved hframeMoved
      cache hcacheMoved hclosed hroot classId target htargetMoved
  refine ⟨representative, hmember, ?_, ?_, hfirst⟩
  · have hs := hfiber.1
    rw [hsupportEq] at hs
    exact (adjacentSwapRelationSequence_iff_inverse
      (support context) positions representative).1 hs
  · have hl := hfiber.2
    rwa [hlabelEq] at hl

end SymPlGH.Problem.CaiChen
