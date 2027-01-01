module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafGraph
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPrivateLeafGraphProgram
public import SymPlGH.Complexity.Structured.Constant

/-!
# Costed writer for one repeated private leaf per vertex

The input supplies a checked graph and a unary repetition count. The
writer retains old edge occurrences and prints one new private-leaf
edge per vertex, repeated in vertex-major order. The old vertex count
and repetition count pay for the complete output word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixExponentLeafGraphProgram := natBitEncoding
abbrev GraphMatrixExponentLeafGraphProgram.U := unaryNatBitEncoding
open GraphMatrixExponentLeafGraphProgram
abbrev GraphMatrixExponentLeafGraphProgram.Pair := prodBitEncoding N_graphMatrixExponentLeafGraphProgram N_graphMatrixExponentLeafGraphProgram
abbrev GraphMatrixExponentLeafGraphProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixExponentLeafGraphProgram.CList := listBitEncoding C
abbrev GraphMatrixExponentLeafGraphProgram.Fields := prodBitEncoding U CList
abbrev GraphMatrixExponentLeafGraphProgram.LeafInput := prodBitEncoding U N_graphMatrixExponentLeafGraphProgram
abbrev Input_graphMatrixExponentLeafGraphProgram := prodBitEncoding Fields U

/-- Numeric endpoints of the one-leaf edge at an old vertex index. -/
def rawExponentLeafPair (n index : ℕ) : ℕ × ℕ :=
  (index, n + index)

/-- Standard-TM2 printer for the two numeric endpoints. -/
noncomputable def rawExponentLeafPairProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) LeafInput Pair := by
  let n := projectFirst U N_graphMatrixExponentLeafGraphProgram
  let index := projectSecond U N_graphMatrixExponentLeafGraphProgram
  let tip := add.comp ((unaryToBinary.comp n).fanout index)
  exact (index.fanout tip).transport
    (fun input => rawExponentLeafPair input.1 input.2)
    (by rintro ⟨vertexCount, position⟩
        simp [rawExponentLeafPair, n, index, tip])

/-- `rawExponentLeafPairProgram` computes `rawExponentLeafPair`. -/
@[simp] theorem rawExponentLeafPairProgram_run
    (n index : ℕ) :
    rawExponentLeafPairProgram.run (n, index) =
      rawExponentLeafPair n index := rfl

/-- Label-zero edge printer for one private leaf. -/
noncomputable def rawExponentLeafConstraintProgram :
    Program (ℕ × ℕ) RawConstraint LeafInput C :=
  rawEqualityEdgeProgram.comp rawExponentLeafPairProgram

/-- One edge per old vertex before repetition. -/
noncomputable def rawExponentLeafRowProgram :
    Program ℕ (List RawConstraint) U CList :=
  (retainedWordRow rawExponentLeafConstraintProgram).comp
    ((Program.identity U).fanout (unaryRange.comp
      (Program.identity U)))

/-- The constraint joining a vertex to its private leaf `n + index`. -/
def rawExponentLeafConstraint (n index : ℕ) : RawConstraint :=
  { label := 0, scope := [index, n + index] }

/-- The row program lists the leaf constraint of each vertex. -/
@[simp] theorem rawExponentLeafRowProgram_run (n : ℕ) :
    rawExponentLeafRowProgram.run n =
      (List.range n).map (rawExponentLeafConstraint n) := by
  simp [rawExponentLeafRowProgram,
    rawExponentLeafConstraintProgram,
    rawExponentLeafConstraint, rawExponentLeafPair]

/-- Retain the source edge row and append each private-leaf edge
`copies` times. -/
noncomputable def rawExponentLeafFieldsProgram :
    Program ((ℕ × List RawConstraint) × ℕ)
      (ℕ × List RawConstraint) Input_graphMatrixExponentLeafGraphProgram Fields := by
  let fields := projectFirst Fields U
  let copies := projectSecond Fields U
  let n := (projectFirst U CList).comp fields
  let old := (projectSecond U CList).comp fields
  let leaves := rawExponentLeafRowProgram.comp n
  let repeated := rawParallelEdgeCopiesProgram.comp
    (leaves.fanout copies)
  let count := addUnary.comp (n.fanout n)
  let constraints := (appendFramedList C).comp
    (old.fanout repeated)
  exact count.fanout constraints

/-- The fields program doubles the vertices and appends the leaf constraints and parallel edges. -/
@[simp] theorem rawExponentLeafFieldsProgram_run
    (n copies : ℕ) (constraints : List RawConstraint) :
    rawExponentLeafFieldsProgram.run ((n, constraints), copies) =
      (n + n,
        constraints ++ rawParallelEdgeCopies
          ((List.range n).map (rawExponentLeafConstraint n)) copies) := by
  simp [rawExponentLeafFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

private theorem exponentLeafOldVertex_val {n : ℕ}
    (vertex : Fin n) :
    (exponentLeafOldVertex vertex).val = vertex.val := rfl

private theorem exponentLeafTip_val {n : ℕ}
    (vertex : Fin n) :
    (exponentLeafTip vertex).val = n + vertex.val := rfl

private theorem rawExponentLeafRow_eq_semantic (n : ℕ) :
    (List.range n).map (rawExponentLeafConstraint n) =
      (List.ofFn fun vertex : Fin n =>
        (exponentLeafOldVertex vertex,
          exponentLeafTip vertex)).map fun edge =>
            ({ label := 0,
               scope := [edge.1.val, edge.2.val] } :
              RawConstraint) := by
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro index _
  simp [rawExponentLeafConstraint,
    exponentLeafOldVertex_val, exponentLeafTip_val]

private theorem rawExponentLeafCopies_map {n : ℕ}
    (f : (Fin n × Fin n) → RawConstraint)
    (entries : List (Fin n × Fin n)) (copies : ℕ) :
    rawParallelEdgeCopies (entries.map f) copies =
      (parallelEdgeCopies entries copies).map f := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      simp only [List.map_cons, rawParallelEdgeCopies,
        parallelEdgeCopies, List.flatMap_cons,
        List.map_append, List.map_replicate]
      simpa [rawParallelEdgeCopies, parallelEdgeCopies] using ih

/-- The raw writer's output is exactly the checked repeated-leaf
graph, including isolates and the zero-copy case. -/
theorem rawExponentLeafFieldsProgram_eq_semantic
    (source : Code) (copies : ℕ) :
    rawExponentLeafFieldsProgram.run
      (source.val.serialise, copies) =
      (exponentLeafCode (edgesOfCode source) copies).val.serialise := by
  rw [rawExponentLeafFieldsProgram_run]
  change
    (source.val.variableCount + source.val.variableCount,
      source.val.constraints ++
        rawParallelEdgeCopies
          ((List.range source.val.variableCount).map
            (rawExponentLeafConstraint source.val.variableCount)) copies) =
    (source.val.variableCount + source.val.variableCount,
      (exponentLeafEdges (edgesOfCode source) copies).map
        (fun edge =>
          ({ label := 0,
             scope := [edge.1.val, edge.2.val] } :
            RawConstraint)))
  rw [source_constraints_eq_edge_rows]
  simp only [exponentLeafEdges, List.map_append, List.map_map]
  congr 1
  congr 1
  rw [rawExponentLeafRow_eq_semantic]
  exact rawExponentLeafCopies_map _ _ _

/-- A checked standard-TM2 writer for the repeated-leaf graph. The
repetition count is unary input data. -/
noncomputable def exponentLeafGraphCodeProgram :
    Program (Code × ℕ) Code
      (prodBitEncoding bitEncoding U) bitEncoding := by
  have hpoly : PolytimeComputable
      (prodBitEncoding bitEncoding U) bitEncoding
      (fun input : Code × ℕ =>
        exponentLeafCode (edgesOfCode input.1) input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code × ℕ =>
        (input.1.val.serialise, input.2))
      (function := fun input : Code × ℕ =>
        exponentLeafCode (edgesOfCode input.1) input.2)
      (raw := rawExponentLeafFieldsProgram.polytime)
    · intro _; rfl
    · rintro ⟨source, copies⟩
      change Fields.encode (rawExponentLeafFieldsProgram.run
        (source.val.serialise, copies)) =
        Fields.encode
          (exponentLeafCode (edgesOfCode source) copies).val.serialise
      rw [rawExponentLeafFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `exponentLeafGraphCodeProgram` computes `exponentLeafCode`. -/
@[simp] theorem exponentLeafGraphCodeProgram_run
    (source : Code) (copies : ℕ) :
    exponentLeafGraphCodeProgram.run (source, copies) =
      exponentLeafCode (edgesOfCode source) copies := rfl

end SymPlGH.Problem.GraphMatrix
