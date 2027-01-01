module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColourChoiceSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.OfPolytime
public import Mathlib.Tactic

/-!
# Source-paid one-hot choice graph writer

The physical input contains the declared vertex count in unary and an
ordered row of binary edge constraints. The writer prints three ordered
triangle edges per source vertex and three same-colour conflict edges
per source edge occurrence. Source loops and repeated occurrences retain
their respective blocks in the printed row.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixThreeColourChoiceGraphProgram := natBitEncoding
abbrev GraphMatrixThreeColourChoiceGraphProgram.U := unaryNatBitEncoding
open GraphMatrixThreeColourChoiceGraphProgram
abbrev GraphMatrixThreeColourChoiceGraphProgram.Pair := prodBitEncoding N_graphMatrixThreeColourChoiceGraphProgram N_graphMatrixThreeColourChoiceGraphProgram
abbrev GraphMatrixThreeColourChoiceGraphProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixThreeColourChoiceGraphProgram.CList := listBitEncoding C
abbrev GraphMatrixThreeColourChoiceGraphProgram.Fields := prodBitEncoding U CList

/-- Triple a binary vertex index and add one of the three fixed offsets. -/
noncomputable def threeChoiceVertexProgram (colour : Fin 3) :
    Program ℕ ℕ N_graphMatrixThreeColourChoiceGraphProgram N_graphMatrixThreeColourChoiceGraphProgram := by
  let identity : Program ℕ ℕ N_graphMatrixThreeColourChoiceGraphProgram N_graphMatrixThreeColourChoiceGraphProgram := Program.identity N_graphMatrixThreeColourChoiceGraphProgram
  let twice := add.comp (identity.fanout identity)
  let thrice := add.comp (twice.fanout identity)
  exact if colour.val = 0 then thrice else
    if colour.val = 1 then successor.comp thrice else
      successor.comp (successor.comp thrice)

/-- The choice vertex of a colour at a vertex is `colour + 3 * vertex`. -/
@[simp] theorem threeChoiceVertexProgram_run (colour : Fin 3)
    (vertex : ℕ) :
    (threeChoiceVertexProgram colour).run vertex =
      colour.val + 3 * vertex := by
  by_cases hzero : colour.val = 0
  · simp [threeChoiceVertexProgram, hzero]
    omega
  by_cases hone : colour.val = 1
  · simp [threeChoiceVertexProgram, hone]
    omega
  have htwo : colour.val = 2 := by omega
  simp [threeChoiceVertexProgram, hzero, hone]
  omega

/-- The numeric ordered triangle pairs for one source vertex. -/
def rawThreeChoiceTrianglePairs (vertex : ℕ) : List (ℕ × ℕ) :=
  (List.finRange 3).flatMap fun first =>
    ((List.finRange 3).filter fun second => first < second).map
      fun second =>
        (first.val + 3 * vertex, second.val + 3 * vertex)

/-- Print the three local triangle pairs by a fixed program list. -/
noncomputable def rawThreeChoiceTrianglePairsProgram :
    Program ℕ (List (ℕ × ℕ)) N_graphMatrixThreeColourChoiceGraphProgram (listBitEncoding Pair) := by
  let edge (first second : Fin 3) : Program ℕ (ℕ × ℕ) N_graphMatrixThreeColourChoiceGraphProgram Pair :=
    (threeChoiceVertexProgram first).fanout
      (threeChoiceVertexProgram second)
  exact listFixedPrograms N_graphMatrixThreeColourChoiceGraphProgram Pair
    ((List.finRange 3).flatMap fun first =>
      ((List.finRange 3).filter fun second => first < second).map
        (edge first))

/-- `rawThreeChoiceTrianglePairsProgram` computes `rawThreeChoiceTrianglePairs`. -/
@[simp] theorem rawThreeChoiceTrianglePairsProgram_run (vertex : ℕ) :
    rawThreeChoiceTrianglePairsProgram.run vertex =
      rawThreeChoiceTrianglePairs vertex := by
  simp [rawThreeChoiceTrianglePairsProgram,
    rawThreeChoiceTrianglePairs, List.map_flatMap,
    List.map_map, Function.comp_def]

/-- The numeric same-colour conflict pairs for one raw source edge. -/
def rawThreeChoiceConflictPairs (edge : RawConstraint) :
    List (ℕ × ℕ) :=
  (List.finRange 3).map fun colour =>
    (colour.val + 3 * (edge.scope[0]?.getD 0),
     colour.val + 3 * (edge.scope[1]?.getD 0))

/-- Print one same-colour pair for every colour. -/
noncomputable def rawThreeChoiceConflictPairsProgram :
    Program RawConstraint (List (ℕ × ℕ)) C
      (listBitEncoding Pair) := by
  let edge (colour : Fin 3) :
      Program RawConstraint (ℕ × ℕ) C Pair :=
    ((threeChoiceVertexProgram colour).comp (rawEndpointProgram 0)).fanout
      ((threeChoiceVertexProgram colour).comp (rawEndpointProgram 1))
  exact listFixedPrograms C Pair
    ((List.finRange 3).map edge)

/-- `rawThreeChoiceConflictPairsProgram` computes `rawThreeChoiceConflictPairs`. -/
@[simp] theorem rawThreeChoiceConflictPairsProgram_run
    (edge : RawConstraint) :
    rawThreeChoiceConflictPairsProgram.run edge =
      rawThreeChoiceConflictPairs edge := by
  simp [rawThreeChoiceConflictPairsProgram,
    rawThreeChoiceConflictPairs, List.map_map]

/-- Print the local triangle constraints for one binary vertex index. -/
noncomputable def rawThreeChoiceTriangleConstraintsProgram :
    Program ℕ (List RawConstraint) N_graphMatrixThreeColourChoiceGraphProgram CList :=
  (mapFramedList rawEqualityEdgeProgram).comp
    rawThreeChoiceTrianglePairsProgram

/-- Print the same-colour constraints for one raw edge occurrence. -/
noncomputable def rawThreeChoiceConflictConstraintsProgram :
    Program RawConstraint (List RawConstraint) C CList :=
  (mapFramedList rawEqualityEdgeProgram).comp
    rawThreeChoiceConflictPairsProgram

/-- Print the complete triangle block from a unary source vertex count. -/
noncomputable def rawThreeChoiceTriangleRowProgram :
    Program ℕ (List RawConstraint) U CList :=
  (flattenFramedList C).comp
    ((mapFramedList rawThreeChoiceTriangleConstraintsProgram).comp
      unaryRange)

/-- Print the complete conflict block from the source edge frames. -/
noncomputable def rawThreeChoiceConflictRowProgram :
    Program (List RawConstraint) (List RawConstraint) CList CList :=
  (flattenFramedList C).comp
    (mapFramedList rawThreeChoiceConflictConstraintsProgram)

/-- The raw physical output fields, including the declared tripled
vertex count. -/
noncomputable def rawThreeChoiceFieldsProgram :
    Program (ℕ × List RawConstraint)
      (ℕ × List RawConstraint) Fields Fields := by
  let vertexCount := projectFirst U CList
  let constraints := projectSecond U CList
  let tripled := mulUnary.comp
    (vertexCount.fanout (constant Fields U 3))
  let triangles := rawThreeChoiceTriangleRowProgram.comp vertexCount
  let conflicts := rawThreeChoiceConflictRowProgram.comp constraints
  let rows := (appendFramedList C).comp (triangles.fanout conflicts)
  exact tripled.fanout rows

/-- The raw pair row of every triangle block, in source-vertex order. -/
def rawThreeChoiceTriangleRow (vertexCount : ℕ) :
    List (ℕ × ℕ) :=
  (List.range vertexCount |>.map rawThreeChoiceTrianglePairs).flatten

/-- The raw pair row of every conflict block, in source-edge order. -/
def rawThreeChoiceConflictRow (constraints : List RawConstraint) :
    List (ℕ × ℕ) :=
  (constraints.map rawThreeChoiceConflictPairs).flatten

def rawChoiceConstraint (pair : ℕ × ℕ) : RawConstraint :=
  { label := 0, scope := [pair.1, pair.2] }

/-- The program lists the triangle constraints at a vertex. -/
@[simp] theorem rawThreeChoiceTriangleConstraintsProgram_run
    (vertex : ℕ) :
    rawThreeChoiceTriangleConstraintsProgram.run vertex =
      (rawThreeChoiceTrianglePairs vertex).map rawChoiceConstraint := by
  simp [rawThreeChoiceTriangleConstraintsProgram,
    rawChoiceConstraint]

/-- The program lists the conflict constraints of an edge. -/
@[simp] theorem rawThreeChoiceConflictConstraintsProgram_run
    (edge : RawConstraint) :
    rawThreeChoiceConflictConstraintsProgram.run edge =
      (rawThreeChoiceConflictPairs edge).map rawChoiceConstraint := by
  simp [rawThreeChoiceConflictConstraintsProgram,
    rawChoiceConstraint]

/-- The program lists the triangle constraints of all vertices. -/
@[simp] theorem rawThreeChoiceTriangleRowProgram_run
    (vertexCount : ℕ) :
    rawThreeChoiceTriangleRowProgram.run vertexCount =
      (rawThreeChoiceTriangleRow vertexCount).map rawChoiceConstraint := by
  simp [rawThreeChoiceTriangleRowProgram,
    rawThreeChoiceTriangleRow, List.map_flatten,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro vertex _
  exact rawThreeChoiceTriangleConstraintsProgram_run vertex

/-- The program lists the conflict constraints of all edges. -/
@[simp] theorem rawThreeChoiceConflictRowProgram_run
    (constraints : List RawConstraint) :
    rawThreeChoiceConflictRowProgram.run constraints =
      (rawThreeChoiceConflictRow constraints).map rawChoiceConstraint := by
  simp [rawThreeChoiceConflictRowProgram,
    rawThreeChoiceConflictRow, List.map_flatten,
    List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro edge _
  exact rawThreeChoiceConflictConstraintsProgram_run edge

/-- The fields program triples the vertices and lists the triangle and conflict constraints. -/
@[simp] theorem rawThreeChoiceFieldsProgram_run
    (vertexCount : ℕ) (constraints : List RawConstraint) :
    rawThreeChoiceFieldsProgram.run (vertexCount, constraints) =
      (vertexCount * 3,
        (rawThreeChoiceTriangleRow vertexCount ++
          rawThreeChoiceConflictRow constraints).map
            rawChoiceConstraint) := by
  simp [rawThreeChoiceFieldsProgram,
    List.map_append]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem rawThreeChoiceTriangleRow_eq_semantic
    (n : ℕ) :
    rawThreeChoiceTriangleRow n =
      (threeChoiceTriangleEdges n).map fun edge =>
        ((finProdFinEquiv edge.1).val,
         (finProdFinEquiv edge.2).val) := by
  unfold rawThreeChoiceTriangleRow threeChoiceTriangleEdges
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_flatMap, List.map_map]
  simp [rawThreeChoiceTrianglePairs, List.flatMap_def,
    Function.comp_def,
    finProdFinEquiv]

private theorem rawThreeChoiceConflictRow_eq_semantic
    (source : Code) :
    rawThreeChoiceConflictRow source.val.constraints =
      (threeChoiceConflictEdges (edgesOfCode source)).map
        fun edge =>
          ((finProdFinEquiv edge.1).val,
           (finProdFinEquiv edge.2).val) := by
  rw [source_constraints_eq_edge_rows]
  simp [rawThreeChoiceConflictRow, threeChoiceConflictEdges,
    rawThreeChoiceConflictPairs, List.map_map,
    List.map_flatten,
    Function.comp_def, finProdFinEquiv,
    List.flatMap_def, List.finRange]

/-- The physical fields equal the checked one-hot graph's erased word. -/
theorem rawThreeChoiceFieldsProgram_eq_semantic (source : Code) :
    rawThreeChoiceFieldsProgram.run
      (source.val.variableCount, source.val.constraints) =
      (threeChoiceGraphCode (edgesOfCode source)).val.serialise := by
  rw [rawThreeChoiceFieldsProgram_run]
  change
    (source.val.variableCount * 3,
      (rawThreeChoiceTriangleRow source.val.variableCount ++
        rawThreeChoiceConflictRow source.val.constraints).map
          rawChoiceConstraint) =
    (source.val.variableCount * 3,
      (threeChoiceNumericEdges (edgesOfCode source)).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint))
  simp only [List.map_append, threeChoiceNumericEdges,
    threeChoiceEdges, List.map_map]
  rw [rawThreeChoiceTriangleRow_eq_semantic,
    rawThreeChoiceConflictRow_eq_semantic]
  simp [rawChoiceConstraint, Function.comp_def]

/-- Source-only standard-TM2 printer for the checked one-hot graph. -/
noncomputable def threeChoiceGraphCodeProgram :
    Program Code Code bitEncoding bitEncoding := by
  have hpoly : PolytimeComputable bitEncoding bitEncoding
      (fun source : Code =>
        threeChoiceGraphCode (edgesOfCode source)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val.serialise)
      (function := fun source : Code =>
        threeChoiceGraphCode (edgesOfCode source))
      (raw := rawThreeChoiceFieldsProgram.polytime)
    · intro source
      rfl
    · intro source
      change Fields.encode (rawThreeChoiceFieldsProgram.run
        (source.val.variableCount, source.val.constraints)) =
        Fields.encode
          (threeChoiceGraphCode (edgesOfCode source)).val.serialise
      rw [rawThreeChoiceFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `threeChoiceGraphCodeProgram` computes `threeChoiceGraphCode`. -/
@[simp] theorem threeChoiceGraphCodeProgram_run (source : Code) :
    threeChoiceGraphCodeProgram.run source =
      threeChoiceGraphCode (edgesOfCode source) := rfl

end SymPlGH.Problem.GraphMatrix
