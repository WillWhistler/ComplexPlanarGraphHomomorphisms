module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixCableRowProgram
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Standard-TM2 raw cable graph compiler

The source raw word is a unary variable count paired with a framed
list of graph rows. The compiler multiplies the unary count by the
fixed cable width and maps the exact row writer over the occurrence
list. This stage is total on malformed raw records; the checked-code
lift is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixCableRawProgram.U := unaryNatBitEncoding
open GraphMatrixCableRawProgram
abbrev GraphMatrixCableRawProgram.C := RawConstraint.bitEncoding
abbrev GraphMatrixCableRawProgram.E := listBitEncoding C
abbrev GraphMatrixCableRawProgram.I := prodBitEncoding U E

/-- Total numeric raw transformation underlying the checked cable
compiler. -/
def rawCableCode (k : ℕ) (code : RawInstance) : RawInstance :=
  { variableCount := code.variableCount * k
    constraints := code.constraints.map (rawCableRow k) }

/-- The exact raw-code writer built from unary multiplication and a
framed list map of the fixed-width row client. -/
noncomputable def rawCableCodeProgram (k : ℕ) :
    Program RawInstance RawInstance
      RawInstance.complexityBitEncoding
      RawInstance.complexityBitEncoding := by
  let vertexCount : Program (ℕ × List RawConstraint) ℕ I U :=
    projectFirst U E
  let width : Program (ℕ × List RawConstraint) ℕ I U :=
    constant I U k
  let count := mulUnary.comp (vertexCount.fanout width)
  let sourceRows : Program (ℕ × List RawConstraint)
      (List RawConstraint) I E :=
    projectSecond U E
  let rows := (mapFramedList (rawCableRowProgram k)).comp sourceRows
  let fields := count.fanout rows
  refine {
    run := rawCableCode k
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := rawCableCode k)
      (raw := fields.outputSize)
    · intro code; rfl
    · intro code
      change I.encode (fields.run code.serialise) =
        RawInstance.complexityBitEncoding.encode (rawCableCode k code)
      simp [fields, count, vertexCount, width, rows, sourceRows,
        rawCableCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := rawCableCode k)
      (raw := fields.polytime)
    · intro code; rfl
    · intro code
      change I.encode (fields.run code.serialise) =
        RawInstance.complexityBitEncoding.encode (rawCableCode k code)
      simp [fields, count, vertexCount, width, rows, sourceRows,
        rawCableCode]
      rfl

/-- `rawCableCodeProgram` computes `rawCableCode`. -/
@[simp] theorem rawCableCodeProgram_run (k : ℕ)
    (code : RawInstance) :
    (rawCableCodeProgram k).run code = rawCableCode k code := rfl

/-- On a validated public graph word, the total numeric compiler is
exactly the checked cable code whose value and size were proved. -/
theorem rawCableCode_eq_checked {K : Type*} {k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K)
    (code : Code) :
    rawCableCode k code.val =
      (cableCheckedOfGraph colour M code).val := by
  have hsource : code.val =
      (ofEdges code.val.variableCount (edgesOfCode code)).val :=
    congrArg Subtype.val (ofEdges_edgesOfCode code).symm
  rw [hsource]
  simp [rawCableCode, cableCheckedOfGraph, cableCheckedCode,
    ofEdges, List.map_map, rawCableRow_ofGraphEdge]

/-- Full source-paid standard-TM2 writer from the public fixed-matrix
graph code to the checked base-domain cable CSP code. The output
encoding erases validation proofs exactly; its source-paid quadratic
size envelope is `cableCheckedOfGraph_size_le`. -/
noncomputable def cableCheckedOfGraphProgram
    {K : Type*} {k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K) :
    Program Code (CheckedRawCSP (cableMatrixLanguage colour M))
      bitEncoding
      (checkedRawCSPBitEncoding (cableMatrixLanguage colour M)) := by
  let raw := rawCableCodeProgram k
  refine {
    run := cableCheckedOfGraph colour M
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := Subtype.val)
      (function := cableCheckedOfGraph colour M)
      (raw := raw.outputSize)
    · intro code; rfl
    · intro code
      change RawInstance.complexityBitEncoding.encode
          (rawCableCode k code.val) =
        (checkedRawCSPBitEncoding (cableMatrixLanguage colour M)).encode
          (cableCheckedOfGraph colour M code)
      rw [rawCableCode_eq_checked colour M code]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := cableCheckedOfGraph colour M)
      (raw := raw.polytime)
    · intro code; rfl
    · intro code
      change RawInstance.complexityBitEncoding.encode
          (rawCableCode k code.val) =
        (checkedRawCSPBitEncoding (cableMatrixLanguage colour M)).encode
          (cableCheckedOfGraph colour M code)
      rw [rawCableCode_eq_checked colour M code]
      rfl

/-- `cableCheckedOfGraphProgram` computes `cableCheckedOfGraph`. -/
@[simp] theorem cableCheckedOfGraphProgram_run
    {K : Type*} {k d : ℕ}
    (colour : Fin (d ^ k) ≃ (Fin k → Fin d))
    (M : Fin (d ^ k) → Fin (d ^ k) → K)
    (code : Code) :
    (cableCheckedOfGraphProgram colour M).run code =
      cableCheckedOfGraph colour M code := rfl

end SymPlGH.Problem.GraphMatrix
