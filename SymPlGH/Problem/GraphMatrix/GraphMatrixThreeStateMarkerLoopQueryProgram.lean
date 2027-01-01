module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerNodes
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Source-paid three-state loop-query writer

The writer appends the ordered self-loop occurrence row to the checked
source's physical constraint row. The copy count is unary in the input.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixThreeStateMarkerLoopQueryProgram := natBitEncoding
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.U := unaryNatBitEncoding
open GraphMatrixThreeStateMarkerLoopQueryProgram
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.RawInput := prodBitEncoding RawSource U
abbrev GraphMatrixThreeStateMarkerLoopQueryProgram.RawFields := prodBitEncoding U CList

/-- Ordered numeric raw loop constraints, vertex-major and copy-minor. -/
def rawThreeStateMarkerLoops (n k : ℕ) : List RawConstraint :=
  (List.range n).flatMap fun vertex =>
    List.replicate k
      ({ label := 0, scope := [vertex, vertex] } : RawConstraint)

noncomputable def rawThreeStateMarkerLoopConstraintProgram :
    Program (ℕ × ℕ) RawConstraint
      (prodBitEncoding N_graphMatrixThreeStateMarkerLoopQueryProgram N_graphMatrixThreeStateMarkerLoopQueryProgram) C :=
  let vertex := projectFirst N_graphMatrixThreeStateMarkerLoopQueryProgram N_graphMatrixThreeStateMarkerLoopQueryProgram
  rawEqualityEdgeProgram.comp (vertex.fanout vertex)

/-- The loop constraint program returns the loop at the vertex. -/
@[simp] theorem rawThreeStateMarkerLoopConstraintProgram_run
    (vertex copy : ℕ) :
    rawThreeStateMarkerLoopConstraintProgram.run
      (vertex, copy) =
      { label := 0, scope := [vertex, vertex] } := by
  simp [rawThreeStateMarkerLoopConstraintProgram]

/-- Standard-TM2 printer for the complete loop row from unary widths. -/
noncomputable def rawThreeStateMarkerLoopsProgram :
    Program (ℕ × ℕ) (List RawConstraint)
      (prodBitEncoding U U) CList := by
  let vertices := unaryRange.comp (projectFirst U U)
  let copies := unaryRange.comp (projectSecond U U)
  exact (mapFramedList rawThreeStateMarkerLoopConstraintProgram).comp
    ((cartesianFramedList N_graphMatrixThreeStateMarkerLoopQueryProgram N_graphMatrixThreeStateMarkerLoopQueryProgram).comp
      (vertices.fanout copies))

/-- `rawThreeStateMarkerLoopsProgram` computes `rawThreeStateMarkerLoops`. -/
@[simp] theorem rawThreeStateMarkerLoopsProgram_run
    (n k : ℕ) :
    rawThreeStateMarkerLoopsProgram.run (n, k) =
      rawThreeStateMarkerLoops n k := by
  simp [rawThreeStateMarkerLoopsProgram,
    rawThreeStateMarkerLoops, List.flatMap_def,
    List.map_map, Function.comp_def]

/-- The erased raw source fields for the checked loop query. -/
noncomputable def rawThreeStateMarkerQueryFieldsProgram :
    Program (RawInstance × ℕ) (ℕ × List RawConstraint)
      RawInput RawFields := by
  let source := projectFirst RawSource U
  let k := projectSecond RawSource U
  let fields := rawIndependentSetSourceFieldsProgram.comp source
  let vertices := (projectFirst U CList).comp fields
  let constraints := (projectSecond U CList).comp fields
  let loops := rawThreeStateMarkerLoopsProgram.comp
    (vertices.fanout k)
  let edges := (appendFramedList C).comp
    (constraints.fanout loops)
  exact vertices.fanout edges

/-- The fields program appends `k` loops at each vertex. -/
@[simp] theorem rawThreeStateMarkerQueryFieldsProgram_run
    (raw : RawInstance) (k : ℕ) :
    rawThreeStateMarkerQueryFieldsProgram.run (raw, k) =
      (raw.variableCount,
        raw.constraints ++ rawThreeStateMarkerLoops raw.variableCount k) := by
  simp [rawThreeStateMarkerQueryFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawThreeStateMarkerLoops_eq_semantic (n k : ℕ) :
    rawThreeStateMarkerLoops n k =
      (threeStateMarkerLoops n k).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  simp [rawThreeStateMarkerLoops, threeStateMarkerLoops,
    diagonalLoopCopies,
    List.map_flatMap, List.map_replicate,
    ← List.map_coe_finRange_eq_range,
    List.flatMap_map]

/-- The fields program builds the marker loop query. -/
theorem rawThreeStateMarkerQueryFieldsProgram_eq_semantic
    (source : Code) (k : ℕ) :
    rawThreeStateMarkerQueryFieldsProgram.run
      (source.val, k) =
        (threeStateMarkerLoopQuery source k).val.serialise := by
  rw [rawThreeStateMarkerQueryFieldsProgram_run]
  change
    (source.val.variableCount,
      source.val.constraints ++
        rawThreeStateMarkerLoops source.val.variableCount k) =
    (source.val.variableCount,
      ((edgesOfCode source ++
        threeStateMarkerLoops source.val.variableCount k).map
          (fun edge =>
            ({ label := 0, scope := [edge.1.val, edge.2.val] } :
              RawConstraint))))
  rw [source_constraints_eq_edge_rows,
    List.map_append, rawThreeStateMarkerLoops_eq_semantic]

/-- The checked public output has the exact printed raw fields. -/
noncomputable def threeStateMarkerLoopQueryProgram :
    Program (Code × ℕ) Code
      (prodBitEncoding bitEncoding U) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding U) bitEncoding
      (fun input : Code × ℕ =>
        threeStateMarkerLoopQuery input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × ℕ => (input.1.val, input.2))
      (function := fun input : Code × ℕ =>
        threeStateMarkerLoopQuery input.1 input.2)
      (raw := rawThreeStateMarkerQueryFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, k⟩
      change RawFields.encode
        (rawThreeStateMarkerQueryFieldsProgram.run
          (source.val, k)) =
        RawFields.encode
          (threeStateMarkerLoopQuery source k).val.serialise
      rw [rawThreeStateMarkerQueryFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- The marker loop query program writes the query with `k` loops. -/
@[simp] theorem threeStateMarkerLoopQueryProgram_run
    (source : Code) (k : ℕ) :
    threeStateMarkerLoopQueryProgram.run (source, k) =
      threeStateMarkerLoopQuery source k := rfl

end SymPlGH.Problem.GraphMatrix
