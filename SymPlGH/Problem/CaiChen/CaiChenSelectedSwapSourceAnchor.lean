module

public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceProgram
public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentSequenceClassRepresentative

/-!
# Anchors printed from the complete selected-coordinate source

The costed source program carries one physical adjacent word through
the moved frame, numeric pair context, fresh cache and original-order
class-row printer. Under the supplied original class-label oracle and
Type Partition for that moved order, every original class member has
a printed anchor agreeing at the chosen coordinate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- The fully assembled standard-TM2 program prints an original-order
anchor for every supported member of the selected class. -/
theorem selectedSwapSourceClassRowsProgram_anchor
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
    (chosen : Fin (arity context))
    (hpartition : IsPrefixTypePartition
      (AdjacentSwapRelationSequence (support context)
        (selectedSwapWordPositionsPositive hpositive chosen))
      (fun tuple => label context
        (inverseTypedSwapSequence
          (selectedSwapWordPositionsPositive hpositive chosen) tuple)))
    (classId : Fin d)
    (originalTarget : Fin (arity context) → Fin d)
    (htarget : support context originalTarget ∧
      label context originalTarget = classId) :
    ∃ anchor : Fin (arity context) → Fin d,
      List.ofFn anchor ∈
        (selectedSwapSourceClassRowsProgram
          contextEncoding d default operation arity
          support label oracle reset).run
            ((context, ((markers, rows), chosen.val)), classId) ∧
      support context anchor ∧
      label context anchor = classId ∧
      anchor chosen = originalTarget chosen := by
  let positions :=
    selectedSwapWordPositionsPositive hpositive chosen
  let movedContext : NumericSwapSequenceContext Context :=
    (context, positions.map fun pair =>
      (pair.1.val, pair.2.val))
  let finalFrame :=
    (adjacentCompressedCappedSequenceProgram
      d default operation).run
        ((markers, rows), positions.map fun pair => pair.1.val)
  let C := numericSwapSequenceContextEncoding contextEncoding
  let initial :=
    (physicalTypeInitialStateProgram C d).run
      (movedContext, (markers, finalFrame.2))
  let result :=
    (physicalTypeBudgetedSearchProgram
      C d default operation
      (numericSwapSequenceArity arity)
      (NumericSwapSequenceSupport d default arity support)
      (numericSwapSequenceLabel d default arity label)
      (numericSwapSequenceClassLabelOracle
        contextEncoding d default arity support label oracle)
      reset).run initial
  let cache := result.2.2.1.2
  have hvalid : AdjacentSwapSequenceValid positions :=
    selectedSwapWordPositionsPositive_valid hpositive chosen
  let movedTarget :=
    swapTuple ⟨0, hpositive⟩ chosen originalTarget
  have hinverseTarget :
      inverseTypedSwapSequence positions movedTarget =
        originalTarget := by
    rw [selectedSwapWordPositionsPositive_inverse_eq_swap]
    exact swapTuple_swap ⟨0, hpositive⟩ chosen originalTarget
  have htargetMoved :
      AdjacentSwapRelationSequence
        (support context) positions movedTarget ∧
      label context
        (inverseTypedSwapSequence positions movedTarget) =
          classId := by
    constructor
    · rw [adjacentSwapRelationSequence_iff_inverse,
        hinverseTarget]
      exact htarget.1
    · rw [hinverseTarget]
      exact htarget.2
  obtain ⟨representative, hprinted, hsupport,
      hlabel, hfirst⟩ :=
    adjacentCappedSequence_classRepresentative_firstWitness
      contextEncoding d default operation hmalTsev
      arity support label oracle reset context hpositive
      hpreserves markers hlen rows hrows hframe
      positions hvalid hpartition classId movedTarget
      htargetMoved
  let anchor := inverseTypedSwapSequence positions representative
  have hchosen : anchor chosen = originalTarget chosen := by
    calc
      anchor chosen = representative ⟨0, hpositive⟩ := by
        change (inverseTypedSwapSequence positions representative)
          chosen = representative ⟨0, hpositive⟩
        change (inverseTypedSwapSequence
          (selectedSwapWordPositionsPositive hpositive chosen)
          representative) chosen = _
        rw [selectedSwapWordPositionsPositive_inverse_eq_swap]
        simp [swapTuple]
      _ = movedTarget ⟨0, hpositive⟩ := hfirst
      _ = originalTarget chosen := by simp [movedTarget, swapTuple]
  have hframeHead : finalFrame.1 = markers :=
    (adjacentCompressedCappedSequenceProgram_frame
      default operation hmalTsev (support context) hpreserves
      markers hlen rows hrows hframe positions hvalid).1
  have hframeEq : finalFrame = (markers, finalFrame.2) := by
    exact Prod.ext hframeHead rfl
  have hcacheEq :
      (numericSwapSequenceFreshCacheProgram
        contextEncoding d default operation arity support
        label oracle reset).run
          (movedContext, finalFrame) = cache := by
    rw [hframeEq]
    exact numericSwapSequenceFreshCacheProgram_run
      contextEncoding d default operation arity support
      label oracle reset (movedContext, (markers, finalFrame.2))
  have horiginalRows :
      List.ofFn anchor ∈
        (numericSwapSequenceOriginalClassRowsProgram
          contextEncoding d default operation arity
          support label oracle).run
            ((movedContext,
              ((markers, finalFrame.2), cache)), classId) := by
    rw [numericSwapSequenceOriginalClassRowsProgram_run,
      numericInverseSwapSequenceRowsProgram_run]
    apply List.mem_map.mpr
    refine ⟨List.ofFn representative, hprinted, ?_⟩
    exact numericSwapSequenceRow_reverse_typed
      default positions representative
  refine ⟨anchor, ?_, hsupport, hlabel, hchosen⟩
  · rw [selectedSwapSourceClassRowsProgram_run,
      selectedSwapFrameCacheProgram_run_valid
        contextEncoding d default operation arity support
        label oracle reset context markers hlen rows
        hpositive chosen]
    change List.ofFn anchor ∈
      (numericSwapSequenceOriginalClassRowsProgram
        contextEncoding d default operation arity support
        label oracle).run
          ((movedContext,
            (finalFrame,
              (numericSwapSequenceFreshCacheProgram
                contextEncoding d default operation arity
                support label oracle reset).run
                  (movedContext, finalFrame))), classId)
    rw [hcacheEq, hframeEq]
    exact horiginalRows

end SymPlGH.Problem.CaiChen
