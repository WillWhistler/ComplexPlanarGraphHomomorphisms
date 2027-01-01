module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerLoopQueryProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Source-paid rectangular marker query row

The checked source physically pays for its declared vertex count.
That count prints the unary schedule `1,...,(n+1)^2` and each checked
loop query in the same order as the positive-moment recovery machine.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixThreeStateMarkerQueryRowProgram := natBitEncoding
abbrev GraphMatrixThreeStateMarkerQueryRowProgram.U := unaryNatBitEncoding
open GraphMatrixThreeStateMarkerQueryRowProgram
abbrev GraphMatrixThreeStateMarkerQueryRowProgram.CList := listBitEncoding RawConstraint.bitEncoding
abbrev GraphMatrixThreeStateMarkerQueryRowProgram.RawSource := RawInstance.complexityBitEncoding

/-- Read the declared public graph vertex count from its raw unary field. -/
noncomputable def threeStateMarkerVertexCountUnaryProgram :
    Program Code ℕ bitEncoding U := by
  let raw : Program RawInstance ℕ RawSource U :=
    (projectFirst U CList).comp
      rawIndependentSetSourceFieldsProgram
  have hpoly : PolytimeComputable bitEncoding U
      (fun source : Code => source.val.variableCount) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val)
      (function := fun source : Code => source.val.variableCount)
      (raw := raw.polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- `threeStateMarkerVertexCountUnaryProgram` returns the number of variables of the source. -/
@[simp] theorem threeStateMarkerVertexCountUnaryProgram_run
    (source : Code) :
    threeStateMarkerVertexCountUnaryProgram.run source =
      source.val.variableCount := rfl

/-- Rectangular fiber count as a source-paid unary number. -/
noncomputable def threeStateMarkerGridCountUnaryProgram :
    Program Code ℕ bitEncoding U :=
  let width := successorUnary.comp
    threeStateMarkerVertexCountUnaryProgram
  mulUnary.comp (width.fanout width)

/-- The grid count is `(n + 1) * (n + 1)`. -/
@[simp] theorem threeStateMarkerGridCountUnaryProgram_run
    (source : Code) :
    threeStateMarkerGridCountUnaryProgram.run source =
      (source.val.variableCount + 1) *
        (source.val.variableCount + 1) := by
  simp [threeStateMarkerGridCountUnaryProgram]

/-- Physical positive loop-copy schedule in unary encoding. -/
noncomputable def threeStateMarkerPositiveScheduleProgram :
    Program Code (List ℕ) bitEncoding (listBitEncoding U) := by
  let count := threeStateMarkerGridCountUnaryProgram
  let indices := unaryRange.comp count
  let toPositive : Program (ℕ × ℕ) ℕ
      (prodBitEncoding U N_graphMatrixThreeStateMarkerQueryRowProgram) U :=
    successorUnary.comp
      (boundedBinaryToUnary.comp (swapProduct U N_graphMatrixThreeStateMarkerQueryRowProgram))
  exact (retainedWordRow toPositive).comp
    (count.fanout indices)

/-- The positive schedule lists the loop counts for all grid cells. -/
@[simp] theorem threeStateMarkerPositiveScheduleProgram_run
    (source : Code) :
    threeStateMarkerPositiveScheduleProgram.run source =
      (List.range ((source.val.variableCount + 1) *
        (source.val.variableCount + 1))).map Nat.succ := by
  simp only [threeStateMarkerPositiveScheduleProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run, successorUnary_run,
    boundedBinaryToUnary_run, swapProduct_run,
    unaryRange_run, threeStateMarkerGridCountUnaryProgram_run]
  apply List.map_congr_left
  intro index hindex
  rw [Nat.min_eq_left (Nat.le_of_lt (List.mem_range.mp hindex))]

/-- Print all exact checked loop queries in positive-moment order. -/
noncomputable def threeStateMarkerQueryRowProgram :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow threeStateMarkerLoopQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      threeStateMarkerPositiveScheduleProgram)

/-- The query row lists the marker loop queries for all grid cells. -/
@[simp] theorem threeStateMarkerQueryRowProgram_run
    (source : Code) :
    threeStateMarkerQueryRowProgram.run source =
      List.ofFn (fun index : Fin ((source.val.variableCount + 1) *
          (source.val.variableCount + 1)) =>
        threeStateMarkerLoopQuery source (index.val + 1)) := by
  simp only [threeStateMarkerQueryRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    threeStateMarkerPositiveScheduleProgram_run,
    threeStateMarkerLoopQueryProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
