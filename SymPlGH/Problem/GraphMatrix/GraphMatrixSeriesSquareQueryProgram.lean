module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteEndpointProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivThickenedPairProgram
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Checked source-only writer for one series center per graph edge

The writer reads each physical binary constraint with its framed
position, prints a fresh vertex numbered after the original vertex
block, and replaces that constraint by two ordered constraints. On
checked sources this is the public series-square graph code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixSeriesSquareQueryProgram := natBitEncoding
abbrev GraphMatrixSeriesSquareQueryProgram.U := unaryNatBitEncoding
open GraphMatrixSeriesSquareQueryProgram
abbrev GraphMatrixSeriesSquareQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixSeriesSquareQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixSeriesSquareQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixSeriesSquareQueryProgram.RawFields := prodBitEncoding U CList
abbrev GraphMatrixSeriesSquareQueryProgram.EntryInput := prodBitEncoding U (prodBitEncoding N_graphMatrixSeriesSquareQueryProgram C)

/-- The total raw pair printed at one physical source constraint.
Short scopes use the generic endpoint selector's zero default. -/
def rawSeriesSquarePair (n index : ℕ)
    (constraint : RawConstraint) : List RawConstraint :=
  [{ label := 0,
     scope := [constraint.scope[0]?.getD 0, n + index] },
   { label := 0,
     scope := [n + index, constraint.scope[1]?.getD 0] }]

/-- Print the two raw edge words of one numbered occurrence. -/
noncomputable def rawSeriesSquarePairProgram :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput CList := by
  let n := projectFirst U (prodBitEncoding N_graphMatrixSeriesSquareQueryProgram C)
  let entry := projectSecond U (prodBitEncoding N_graphMatrixSeriesSquareQueryProgram C)
  let index := (projectFirst N_graphMatrixSeriesSquareQueryProgram C).comp entry
  let constraint := (projectSecond N_graphMatrixSeriesSquareQueryProgram C).comp entry
  let center := add.comp ((unaryToBinary.comp n).fanout index)
  let first := rawEqualityEdgeProgram.comp
    (((rawEndpointProgram 0).comp constraint).fanout center)
  let second := rawEqualityEdgeProgram.comp
    (center.fanout ((rawEndpointProgram 1).comp constraint))
  exact (listFixedPrograms EntryInput C [first, second]).transport
    (fun input => rawSeriesSquarePair input.1 input.2.1 input.2.2)
    (by
      rintro ⟨vertices, position, edge⟩
      simp [rawSeriesSquarePair, n, entry, index,
        constraint, center, first, second])

/-- `rawSeriesSquarePairProgram` computes `rawSeriesSquarePair`. -/
@[simp] theorem rawSeriesSquarePairProgram_run
    (n index : ℕ) (constraint : RawConstraint) :
    rawSeriesSquarePairProgram.run (n, (index, constraint)) =
      rawSeriesSquarePair n index constraint := rfl

/-- Total raw occurrence-major subdivision row. -/
def rawSeriesSquareConstraints (n : ℕ)
    (constraints : List RawConstraint) : List RawConstraint :=
  (constraints.mapIdx fun index constraint =>
    rawSeriesSquarePair n index constraint).flatten

/-- A source-paid program for the complete raw constraint row. -/
noncomputable def rawSeriesSquareConstraintsProgram :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U CList) CList :=
  (flattenFramedList C).comp
    (indexedRetainedWordRow rawSeriesSquarePairProgram)

/-- `rawSeriesSquareConstraintsProgram` computes `rawSeriesSquareConstraints`. -/
@[simp] theorem rawSeriesSquareConstraintsProgram_run
    (n : ℕ) (constraints : List RawConstraint) :
    rawSeriesSquareConstraintsProgram.run (n, constraints) =
      rawSeriesSquareConstraints n constraints := by
  simp [rawSeriesSquareConstraintsProgram, rawSeriesSquareConstraints]

/-- Raw vertex count and two-edge row, before proof-erased
checked-code wrapping. -/
noncomputable def rawSeriesSquareFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields := by
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U CList).comp fields
  let constraints := (projectSecond U CList).comp fields
  let m := (framedListLengthUnary C).comp constraints
  let total := addUnary.comp (n.fanout m)
  let edges := rawSeriesSquareConstraintsProgram.comp
    (n.fanout constraints)
  exact total.fanout edges

/-- The fields program adds one centre vertex per constraint. -/
@[simp] theorem rawSeriesSquareFieldsProgram_run
    (raw : RawInstance) :
    rawSeriesSquareFieldsProgram.run raw =
      (raw.variableCount + raw.constraints.length,
        rawSeriesSquareConstraints raw.variableCount
          raw.constraints) := by
  simp [rawSeriesSquareFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

/-- The physical raw output is exactly the erased checked query code. -/
theorem rawSeriesSquareFieldsProgram_eq_semantic
    (source : Code) :
    rawSeriesSquareFieldsProgram.run source.val =
      (seriesSquareCode source).val.serialise := by
  rw [rawSeriesSquareFieldsProgram_run]
  unfold seriesSquareCode
  rw [source_constraints_eq_edge_rows]
  dsimp [ofEdges, RawInstance.serialise]
  simp only [List.length_map]
  congr 1
  simp [rawSeriesSquareConstraints, seriesSquareEdges,
    List.mapIdx_eq_ofFn, List.map_flatten,
    List.map_ofFn, List.getElem_map,
    Function.comp_def, rawSeriesSquarePair,
    seriesSquareOld, seriesSquareCenter]

/-- Checked standard-TM2 query printer. -/
noncomputable def seriesSquareQueryProgram :
    Program Code Code bitEncoding bitEncoding := by
  have hpoly : PolytimeComputable bitEncoding bitEncoding
      seriesSquareCode := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code => input.val)
      (function := seriesSquareCode)
      (raw := rawSeriesSquareFieldsProgram.polytime)
    · intro _; rfl
    · intro source
      change RawFields.encode
        (rawSeriesSquareFieldsProgram.run source.val) =
          RawFields.encode
            (seriesSquareCode source).val.serialise
      rw [rawSeriesSquareFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `seriesSquareQueryProgram` computes `seriesSquareCode`. -/
@[simp] theorem seriesSquareQueryProgram_run (source : Code) :
    seriesSquareQueryProgram.run source = seriesSquareCode source := rfl

end SymPlGH.Problem.GraphMatrix
