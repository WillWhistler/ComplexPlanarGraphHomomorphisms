module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionSemantics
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
# Checked source-only writer for one common target per graph edge

The writer reads each physical binary constraint with its framed
position, prints a fresh vertex numbered after the original vertex
block, and replaces that constraint by two edges pointing to the
center. On checked sources this is the public Gram-subdivision graph
code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixGramSubdivisionQueryProgram := natBitEncoding
abbrev GraphMatrixGramSubdivisionQueryProgram.U := unaryNatBitEncoding
open GraphMatrixGramSubdivisionQueryProgram
abbrev GraphMatrixGramSubdivisionQueryProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixGramSubdivisionQueryProgram.CList := listBitEncoding C
abbrev GraphMatrixGramSubdivisionQueryProgram.RawSource := RawInstance.complexityBitEncoding
abbrev GraphMatrixGramSubdivisionQueryProgram.RawFields := prodBitEncoding U CList
abbrev GraphMatrixGramSubdivisionQueryProgram.EntryInput := prodBitEncoding U (prodBitEncoding N_graphMatrixGramSubdivisionQueryProgram C)

/-- The total raw pair printed at one physical source constraint.
Short scopes use the generic endpoint selector's zero default. -/
def rawGramSubdivisionPair (n index : ℕ)
    (constraint : RawConstraint) : List RawConstraint :=
  [{ label := 0,
     scope := [constraint.scope[0]?.getD 0, n + index] },
   { label := 0,
     scope := [constraint.scope[1]?.getD 0, n + index] }]

/-- Print the two raw edge words of one numbered occurrence. -/
noncomputable def rawGramSubdivisionPairProgram :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput CList := by
  let n := projectFirst U (prodBitEncoding N_graphMatrixGramSubdivisionQueryProgram C)
  let entry := projectSecond U (prodBitEncoding N_graphMatrixGramSubdivisionQueryProgram C)
  let index := (projectFirst N_graphMatrixGramSubdivisionQueryProgram C).comp entry
  let constraint := (projectSecond N_graphMatrixGramSubdivisionQueryProgram C).comp entry
  let center := add.comp ((unaryToBinary.comp n).fanout index)
  let first := rawEqualityEdgeProgram.comp
    (((rawEndpointProgram 0).comp constraint).fanout center)
  let second := rawEqualityEdgeProgram.comp
    (((rawEndpointProgram 1).comp constraint).fanout center)
  exact (listFixedPrograms EntryInput C [first, second]).transport
    (fun input => rawGramSubdivisionPair input.1 input.2.1 input.2.2)
    (by
      rintro ⟨vertices, position, edge⟩
      simp [rawGramSubdivisionPair, n, entry, index,
        constraint, center, first, second])

/-- `rawGramSubdivisionPairProgram` computes `rawGramSubdivisionPair`. -/
@[simp] theorem rawGramSubdivisionPairProgram_run
    (n index : ℕ) (constraint : RawConstraint) :
    rawGramSubdivisionPairProgram.run (n, (index, constraint)) =
      rawGramSubdivisionPair n index constraint := rfl

/-- Total raw occurrence-major subdivision row. -/
def rawGramSubdivisionConstraints (n : ℕ)
    (constraints : List RawConstraint) : List RawConstraint :=
  (constraints.mapIdx fun index constraint =>
    rawGramSubdivisionPair n index constraint).flatten

/-- A source-paid program for the complete raw constraint row. -/
noncomputable def rawGramSubdivisionConstraintsProgram :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U CList) CList :=
  (flattenFramedList C).comp
    (indexedRetainedWordRow rawGramSubdivisionPairProgram)

/-- `rawGramSubdivisionConstraintsProgram` computes `rawGramSubdivisionConstraints`. -/
@[simp] theorem rawGramSubdivisionConstraintsProgram_run
    (n : ℕ) (constraints : List RawConstraint) :
    rawGramSubdivisionConstraintsProgram.run (n, constraints) =
      rawGramSubdivisionConstraints n constraints := by
  simp [rawGramSubdivisionConstraintsProgram, rawGramSubdivisionConstraints]

/-- Raw vertex count and two-edge row, before proof-erased
checked-code wrapping. -/
noncomputable def rawGramSubdivisionFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields := by
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U CList).comp fields
  let constraints := (projectSecond U CList).comp fields
  let m := (framedListLengthUnary C).comp constraints
  let total := addUnary.comp (n.fanout m)
  let edges := rawGramSubdivisionConstraintsProgram.comp
    (n.fanout constraints)
  exact total.fanout edges

/-- The fields program adds one subdivision vertex per constraint. -/
@[simp] theorem rawGramSubdivisionFieldsProgram_run
    (raw : RawInstance) :
    rawGramSubdivisionFieldsProgram.run raw =
      (raw.variableCount + raw.constraints.length,
        rawGramSubdivisionConstraints raw.variableCount
          raw.constraints) := by
  simp [rawGramSubdivisionFieldsProgram]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } :
          RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints)
    (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

/-- The physical raw output is exactly the erased checked query code. -/
theorem rawGramSubdivisionFieldsProgram_eq_semantic
    (source : Code) :
    rawGramSubdivisionFieldsProgram.run source.val =
      (gramSubdivisionCode source).val.serialise := by
  rw [rawGramSubdivisionFieldsProgram_run]
  unfold gramSubdivisionCode
  rw [source_constraints_eq_edge_rows]
  dsimp [ofEdges, RawInstance.serialise]
  simp only [List.length_map]
  congr 1
  simp [rawGramSubdivisionConstraints, gramSubdivisionEdges,
    List.mapIdx_eq_ofFn, List.map_flatten,
    List.map_ofFn, List.getElem_map,
    Function.comp_def, rawGramSubdivisionPair,
    seriesSquareOld, seriesSquareCenter]

/-- Checked standard-TM2 query printer. -/
noncomputable def gramSubdivisionQueryProgram :
    Program Code Code bitEncoding bitEncoding := by
  have hpoly : PolytimeComputable bitEncoding bitEncoding
      gramSubdivisionCode := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code => input.val)
      (function := gramSubdivisionCode)
      (raw := rawGramSubdivisionFieldsProgram.polytime)
    · intro _; rfl
    · intro source
      change RawFields.encode
        (rawGramSubdivisionFieldsProgram.run source.val) =
          RawFields.encode
            (gramSubdivisionCode source).val.serialise
      rw [rawGramSubdivisionFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

/-- `gramSubdivisionQueryProgram` computes `gramSubdivisionCode`. -/
@[simp] theorem gramSubdivisionQueryProgram_run (source : Code) :
    gramSubdivisionQueryProgram.run source = gramSubdivisionCode source := rfl

end SymPlGH.Problem.GraphMatrix
