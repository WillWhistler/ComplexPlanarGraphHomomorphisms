module

public import SymPlGH.Problem.CaiChenAdjacent.CaiChenAdjacentCappedSequence
public import SymPlGH.Problem.CaiChenClass.CaiChenClassLabelSequenceOracle

/-!
# The capped adjacent-swap frame and its transported class oracle

The frame writer takes numeric left positions. The class oracle carries
the full numeric pairs. For a typed adjacent sequence these are the
same coordinate transport, so the writer's frame and the oracle's
support describe one relation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Coordinate swaps preserve a common pointwise polymorphism through
the complete transported relation. -/
theorem adjacentSwapRelationSequence_preserved
    {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (positions : List (Fin n × Fin n)) :
    PreservesRelation operation
      (AdjacentSwapRelationSequence relation positions) := by
  induction positions generalizing relation with
  | nil => exact hpreserves
  | cons pair rest ih =>
      exact ih (SwappedRelation relation pair.1 pair.2)
        (swappedRelation_preserved operation relation hpreserves
          pair.1 pair.2)

/-- The costed frame writer and the costed composite label oracle use
the same transported support on every valid adjacent sequence. -/
theorem adjacentCappedSequence_classLabel_frame
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (context : Context)
    (hpreserves : PreservesRelation operation (support context))
    (markers : List Unit) (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (positions : List
      (Fin (arity context) × Fin (arity context)))
    (hvalid : AdjacentSwapSequenceValid positions) :
    let finalRows :=
      (adjacentCompressedCappedSequenceProgram d default operation).run
        ((markers, rows), positions.map fun pair => pair.1.val)
    finalRows.1 = markers ∧
    MalTsevFrame
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (fun tuple => List.ofFn tuple ∈ finalRows.2) ∧
    (∀ tuple : Fin (arity context) → Fin d,
      List.ofFn tuple ∈ finalRows.2 →
        (numericSwapSequenceClassLabelOracle contextEncoding d default
          arity support label oracle).program.run
            ((context, positions.map fun pair =>
              (pair.1.val, pair.2.val)), List.ofFn tuple) =
          (label context
            (inverseTypedSwapSequence positions tuple)).val) ∧
    (∀ row ∈ finalRows.2, row.length = arity context) ∧
    finalRows.2.length ≤
      max rows.length (1 + arity context * d) := by
  have hresult := adjacentCompressedCappedSequenceProgram_frame
    default operation hmalTsev (support context) hpreserves
    markers hlen rows hrows hframe positions hvalid
  rcases hresult with ⟨hmarkers, htransported, hlength, hcount, _⟩
  have hnumeric : MalTsevFrame
      (NumericSwapSequenceSupport d default arity support
        (context, positions.map fun pair =>
          (pair.1.val, pair.2.val)))
      (fun tuple => List.ofFn tuple ∈
        ((adjacentCompressedCappedSequenceProgram d default operation).run
          ((markers, rows), positions.map fun pair => pair.1.val)).2) := by
    have hrelation :
        NumericSwapSequenceSupport d default arity support
          (context, positions.map fun pair =>
            (pair.1.val, pair.2.val)) =
        AdjacentSwapRelationSequence (support context) positions := by
      funext tuple
      exact propext (numericSwapSequenceSupport_of_valid
        d default arity support context positions tuple)
    rw [hrelation]
    exact htransported
  refine ⟨hmarkers, hnumeric, ?_, hlength, hcount⟩
  intro tuple hrow
  exact numericSwapSequenceClassLabelOracle_valid
    contextEncoding d default arity support label oracle
      context positions tuple (htransported.subset tuple hrow)

end SymPlGH.Problem.CaiChen
