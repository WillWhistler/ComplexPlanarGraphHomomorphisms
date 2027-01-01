module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafRecoveryCorrect
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafQueryRowProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafResponseSize
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISFiniteQuery
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Nonadaptive leaf reduction from three-colouring to independent sets

The checked rational three-colouring graph value is recovered from
natural independent-set answers on one-hot choice graphs with private
leaves. The query row contains one graph for each multiplicity
`t = 0, ..., 3n`, with `n` the declared source vertex count.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

/-- The equality `n*3 = 3*n` preserves each numeric sample index.
This is used to align the physical writer with the interpolation
program's degree-bound convention. -/
private theorem ofFn_three_mul_comm
    {α : Type*} (n : ℕ) (f : ℕ → α) :
    List.ofFn (fun index : Fin (n * 3 + 1) => f index.val) =
      List.ofFn (fun index : Fin (3 * n + 1) => f index.val) := by
  rw [Nat.mul_comm n 3]

/-- Ordered checked independent-set queries at all source-paid leaf
multiplicities. -/
def threeColourLeafQueryRow (source : Code) : List Code :=
  List.ofFn fun index : Fin (source.val.variableCount * 3 + 1) =>
    privateLeafGraphCode
      (threeChoiceNumericEdges (edgesOfCode source)) index.val

/-- `threeColourLeafQueryRowProgram` computes `threeColourLeafQueryRow`. -/
theorem threeColourLeafQueryRowProgram_run_eq
    (source : Code) :
    threeColourLeafQueryRowProgram.run source =
      threeColourLeafQueryRow source := by
  rw [threeColourLeafQueryRowProgram_run]
  exact (ofFn_three_mul_comm source.val.variableCount
    (fun t => privateLeafGraphCode
      (threeChoiceNumericEdges (edgesOfCode source)) t)).symm

/-- Standard-TM2 nonadaptive reduction with exact rational source
values, natural oracle values, public checked graph words, and a
source-paid query schedule. -/
noncomputable def threeColourToOrdinaryISStructuredFiniteQuery :
    StructuredFiniteQuery bitEncoding bitEncoding
      threeColouringPresentation.bitEncoding natBitEncoding
      (value threeColouringMatrix) ordinaryIS where
  queries := threeColourLeafQueryRow
  recover source answers :=
    threeColourLeafRecoveryProgram.run (source, answers)
  correct source := by
    change threeColourLeafRecoveryProgram.run
      (source, (threeColourLeafQueryRow source).map ordinaryIS) =
        value threeColouringMatrix source
    rw [threeColourLeafQueryRow, List.map_ofFn]
    simpa only [Function.comp_def, ordinaryIS] using
      threeColourLeafRecoveryProgram_oracle source
  queryProgram := threeColourLeafQueryRowProgram
  recoveryProgram := threeColourLeafRecoveryProgram
  queryProgram_run source :=
    threeColourLeafQueryRowProgram_run_eq source
  recoveryProgram_run _ := rfl

end SymPlGH.Problem.GraphMatrix
