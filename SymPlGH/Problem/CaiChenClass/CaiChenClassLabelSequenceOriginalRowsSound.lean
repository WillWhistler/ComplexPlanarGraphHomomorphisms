module

public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOriginalRows
public import SymPlGH.Problem.CaiChenClass.CaiChenClassRepresentativeRowProgram
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceFreshCache

/-!
# Soundness of inverse-transported class rows

Every printed moved-order representative is a complete member of
its selected class. The physical inverse word sends it back to the
original relation with the same class label.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A complete moved frame and cache make every original-order
printed row a genuine member of the selected class. -/
theorem numericSwapSequenceOriginalClassRowsProgram_sound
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
    (context : Context)
    (hpositive : 0 < arity context)
    (positions : List
      (Fin (arity context) × Fin (arity context)))
    (hpreserves : PreservesRelation operation
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val))))
    (hpartition : IsPrefixTypePartition
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (numericSwapSequenceLabel d default arity label
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val))))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (numericSwapSequenceLabel d default arity label
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val))) cache)
    (hclosed : IsSuccessorClosedTypeList
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (numericSwapSequenceLabel d default arity label
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ (arity context)⟩ =
      levelTypes
        (NumericSwapSequenceSupport d default arity support
          (context, positions.map fun pair =>
            (pair.1.val, pair.2.val)))
        (numericSwapSequenceLabel d default arity label
          (context, positions.map fun pair =>
            (pair.1.val, pair.2.val))) 0)
    (classId : Fin d)
    (row : List (Fin d))
    (hrow : row ∈
      (numericSwapSequenceOriginalClassRowsProgram
        contextEncoding d default operation arity support
        label oracle).run
          (((context, positions.map fun pair =>
              (pair.1.val, pair.2.val)),
            ((markers, rows), cache)), classId)) :
    ∃ tuple : Fin (arity context) → Fin d,
      List.ofFn tuple = row ∧
      support context tuple ∧
      label context tuple = classId := by
  let numeric := positions.map fun pair =>
    (pair.1.val, pair.2.val)
  let movedContext : NumericSwapSequenceContext Context :=
    (context, numeric)
  let movedSupport :=
    NumericSwapSequenceSupport d default arity support
  let movedLabel :=
    numericSwapSequenceLabel d default arity label
  let movedOracle := numericSwapSequenceClassLabelOracle
    contextEncoding d default arity support label oracle
  rw [numericSwapSequenceOriginalClassRowsProgram_run,
    numericInverseSwapSequenceRowsProgram_run] at hrow
  obtain ⟨movedRow, hmovedRow, hrowEq⟩ :=
    List.mem_map.mp hrow
  obtain ⟨_, movedTuple, hmovedSupport,
    hmovedLabel, hmovedTuple⟩ :=
    classRepresentativeRowProgram_exact
      (numericSwapSequenceContextEncoding contextEncoding)
      d default operation hmalTsev
      (numericSwapSequenceArity arity)
      movedSupport movedLabel movedOracle movedContext
      hpositive hpreserves hpartition
      markers hlen rows hrows hframe cache
      hcache hclosed hroot classId movedRow hmovedRow
  let tuple := inverseTypedSwapSequence positions movedTuple
  have htupleRow : List.ofFn tuple = row := by
    rw [← hrowEq, ← hmovedTuple]
    exact (numericSwapSequenceRow_reverse_typed
      default positions movedTuple).symm
  have hsupport : support context tuple := by
    have hsupport' := hmovedSupport
    change NumericSwapSequenceSupport d default arity
      support (context, positions.map fun pair =>
        (pair.1.val, pair.2.val)) movedTuple at hsupport'
    rw [numericSwapSequenceSupport_of_valid
      d default arity support context positions movedTuple]
      at hsupport'
    exact (adjacentSwapRelationSequence_iff_inverse
      (support context) positions movedTuple).1 hsupport'
  have hlabel : label context tuple = classId := by
    have hlabel' := hmovedLabel
    change numericSwapSequenceLabel d default arity
      label (context, positions.map fun pair =>
        (pair.1.val, pair.2.val)) movedTuple =
          classId at hlabel'
    rw [numericSwapSequenceLabel_of_valid
      d default arity label context positions movedTuple]
      at hlabel'
    exact hlabel'
  exact ⟨tuple, htupleRow, hsupport, hlabel⟩

/-- Every row printed by the complete selected-coordinate source
program is an original-order member of the selected class. -/
theorem selectedSwapSourceClassRowsProgram_sound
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
    (hpreserves : PreservesRelation operation
      (support context))
    (markers : List Unit) (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (chosen : Fin (arity context))
    (hpartition : IsPrefixTypePartition
      (AdjacentSwapRelationSequence (support context)
        (selectedSwapWordPositionsPositive hpositive chosen))
      (fun tuple => label context
        (inverseTypedSwapSequence
          (selectedSwapWordPositionsPositive hpositive chosen)
            tuple)))
    (classId : Fin d)
    (row : List (Fin d))
    (hrow : row ∈
      (selectedSwapSourceClassRowsProgram
        contextEncoding d default operation arity support
        label oracle reset).run
          ((context, ((markers, rows), chosen.val)),
            classId)) :
    ∃ tuple : Fin (arity context) → Fin d,
      List.ofFn tuple = row ∧
      support context tuple ∧
      label context tuple = classId := by
  let positions :=
    selectedSwapWordPositionsPositive hpositive chosen
  let movedContext : NumericSwapSequenceContext Context :=
    (context, positions.map fun pair =>
      (pair.1.val, pair.2.val))
  let finalRows :=
    (adjacentCompressedCappedSequenceProgram d default
      operation).run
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
  have hvalid : AdjacentSwapSequenceValid positions :=
    selectedSwapWordPositionsPositive_valid hpositive chosen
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
  have hframeHead : finalRows.1 = markers := hbridge.1
  have hframeEq : finalRows = (markers, finalRows.2) :=
    Prod.ext hframeHead rfl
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
      (movedSupport movedContext)
      (movedLabel movedContext) := by
    rw [hsupportEq, hlabelEq]
    exact hpartition
  have hcacheResult := adjacentCappedSequence_freshCache
    contextEncoding d default operation hmalTsev
    arity support label oracle reset context hpreserves
    markers hlen rows hrows hframe positions hvalid
    hpartition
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
  have hprepared :
      (selectedSwapFrameCacheProgram contextEncoding d
        default operation arity support label oracle reset).run
          (context, ((markers, rows), chosen.val)) =
      (movedContext, (finalRows, cache)) := by
    rw [selectedSwapFrameCacheProgram_run_valid
      contextEncoding d default operation arity support
      label oracle reset context markers hlen rows
      hpositive chosen]
    change (movedContext,
      (finalRows,
        (numericSwapSequenceFreshCacheProgram
          contextEncoding d default operation arity
          support label oracle reset).run
            (movedContext, finalRows))) = _
    rw [hframeEq]
    rw [numericSwapSequenceFreshCacheProgram_run
      contextEncoding d default operation arity support
      label oracle reset
      (movedContext, (markers, finalRows.2))]
  rw [selectedSwapSourceClassRowsProgram_run,
    hprepared, hframeEq] at hrow
  exact numericSwapSequenceOriginalClassRowsProgram_sound
    contextEncoding d default operation hmalTsev
    arity support label oracle context hpositive
    positions hpresMoved hpartitionMoved markers hlen
    finalRows.2 hrowsMoved hframeMoved cache
    hcacheMoved hclosed hroot classId row hrow

end SymPlGH.Problem.CaiChen
