module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPrivateLeafGraphProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourLeafRecoveryProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPrintedAlignment
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid private-leaf query row for three-colouring

The one-hot graph is printed once per query from the checked source.
The multiplicity schedule is `0, ..., 3n`, paid for by the source's
unary declared vertex count. Query order matches the coefficient
readout and natural response row.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_graphMatrixThreeColourLeafQueryRowProgram := natBitEncoding
abbrev U_graphMatrixThreeColourLeafQueryRowProgram := unaryNatBitEncoding

/-- One source-paid private-leaf query at a unary multiplicity. -/
noncomputable def threeColourLeafQueryProgram :
    Program (Code × ℕ) Code
      (prodBitEncoding bitEncoding U_graphMatrixThreeColourLeafQueryRowProgram) bitEncoding :=
  privateLeafGraphCodeProgram.comp
    (threeChoiceGraphCodeProgram.mapFirst U_graphMatrixThreeColourLeafQueryRowProgram)

/-- `threeColourLeafQueryProgram` computes `privateLeafGraphCode`. -/
@[simp] theorem threeColourLeafQueryProgram_run
    (source : Code) (t : ℕ) :
    threeColourLeafQueryProgram.run (source, t) =
      privateLeafGraphCode
        (threeChoiceNumericEdges (edgesOfCode source)) t := by
  simp [threeColourLeafQueryProgram,
    threeChoiceGraphCode, edgesOfCode_ofEdges]
  rfl

/-- The complete unary multiplicity schedule from physical source
vertex markers. -/
noncomputable def threeColourLeafCopyScheduleProgram :
    Program Code (List ℕ) bitEncoding (listBitEncoding U_graphMatrixThreeColourLeafQueryRowProgram) := by
  let bound := successorUnary.comp threeColourChoiceVertexCountProgram
  let indices := unaryRange.comp bound
  let indexToUnary : Program (ℕ × ℕ) ℕ
      (prodBitEncoding U_graphMatrixThreeColourLeafQueryRowProgram N_graphMatrixThreeColourLeafQueryRowProgram) U_graphMatrixThreeColourLeafQueryRowProgram :=
    boundedBinaryToUnary.comp (swapProduct U_graphMatrixThreeColourLeafQueryRowProgram N_graphMatrixThreeColourLeafQueryRowProgram)
  exact (retainedWordRow indexToUnary).comp
    (bound.fanout indices)

/-- The copy schedule lists the copy counts up to three times the number of vertices. -/
@[simp] theorem threeColourLeafCopyScheduleProgram_run
    (source : Code) :
    threeColourLeafCopyScheduleProgram.run source =
      List.range (3 * source.val.variableCount + 1) := by
  simp only [threeColourLeafCopyScheduleProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run, swapProduct_run,
    boundedBinaryToUnary_run, unaryRange_run,
    successorUnary_run, threeColourChoiceVertexCountProgram_run]
  have hmap :
      List.map (fun entry => min entry
        (3 * source.val.variableCount + 1))
        (List.range (3 * source.val.variableCount + 1)) =
      List.map id (List.range
        (3 * source.val.variableCount + 1)) := by
    apply List.map_congr_left
    intro i hi
    exact Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hi))
  simpa only [List.map_id] using hmap

/-- Print all checked leaf queries for multiplicities `0..3n`. -/
noncomputable def threeColourLeafQueryRowProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow threeColourLeafQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      threeColourLeafCopyScheduleProgram)

/-- The leaf query row program writes the leaf queries. -/
@[simp] theorem threeColourLeafQueryRowProgram_run
    (source : Code) :
    threeColourLeafQueryRowProgram.run source =
      List.ofFn (fun index :
          Fin (3 * source.val.variableCount + 1) =>
        privateLeafGraphCode
          (threeChoiceNumericEdges (edgesOfCode source))
          index.val) := by
  simp only [threeColourLeafQueryRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    threeColourLeafCopyScheduleProgram_run,
    threeColourLeafQueryProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
