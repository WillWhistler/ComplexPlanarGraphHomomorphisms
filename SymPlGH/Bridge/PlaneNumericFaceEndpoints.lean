module

public import SymPlGH.Bridge.PlaneNumericMapTables
public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceIdentifierProgram

/-!
# Costed face endpoints from arbitrary bipartite RawCodes

The two numeric dart tables of an ordered RawCode feed the
polynomial-time face-identifier program. A physically enumerated left
port table supplies exactly one endpoint pair per edge on valid codes.
The dependent RawCode has the same Boolean bytes as its proof-free
numeric version, so the complete producer transports directly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planeNumericFaceEndpoints := natBitEncoding
abbrev PlaneNumericFaceEndpoints.LN := listBitEncoding N_planeNumericFaceEndpoints
open PlaneNumericFaceEndpoints
abbrev PlaneNumericFaceEndpoints.NN := prodBitEncoding N_planeNumericFaceEndpoints N_planeNumericFaceEndpoints
abbrev PlaneNumericFaceEndpoints.LNN := listBitEncoding NN
abbrev NumericMap := prodBitEncoding LN LN
abbrev PlaneNumericFaceEndpoints.Port := prodBitEncoding N_planeNumericFaceEndpoints NN
abbrev PlaneNumericFaceEndpoints.IndexedPort := prodBitEncoding N_planeNumericFaceEndpoints Port
abbrev MapIndexedPort :=
  prodBitEncoding NumericMap IndexedPort

/-- The face IDs of the left and right darts of one enumerated edge. -/
noncomputable def numericRawFaceEndpointAtProgram :
    Program ((List ℕ × List ℕ) ×
      (ℕ × NumericPortRecord)) (ℕ × ℕ)
      MapIndexedPort NN := by
  let tables : Program _ _ MapIndexedPort NumericMap :=
    projectFirst NumericMap IndexedPort
  let indexed : Program _ _ MapIndexedPort IndexedPort :=
    projectSecond NumericMap IndexedPort
  let edge : Program _ _ MapIndexedPort N_planeNumericFaceEndpoints :=
    (projectFirst N_planeNumericFaceEndpoints Port).comp indexed
  let even : Program _ _ MapIndexedPort N_planeNumericFaceEndpoints :=
    add.comp (edge.fanout edge)
  let odd : Program _ _ MapIndexedPort N_planeNumericFaceEndpoints :=
    twoMulAddOne.comp edge
  let source := numericMapFaceIdentifierProgram.comp
    (tables.fanout even)
  let target := numericMapFaceIdentifierProgram.comp
    (tables.fanout odd)
  exact source.fanout target

/-- The face endpoint program computes the faces on the two sides of an edge. -/
@[simp] theorem numericRawFaceEndpointAtProgram_run
    (tables : List ℕ × List ℕ) (edge : ℕ)
    (record : NumericPortRecord) :
    numericRawFaceEndpointAtProgram.run
        (tables, (edge, record)) =
      (numericMapFaceIdentifierProgram.run (tables, 2 * edge),
       numericMapFaceIdentifierProgram.run
        (tables, 2 * edge + 1)) := by
  simp [numericRawFaceEndpointAtProgram,
    Nat.two_mul]

/-- The total numeric endpoint function computed from a proof-free
code. Its left port records serve as the physical edge driver. -/
noncomputable def numericRawFaceEndpointPairs
    (code : NumericCode) : List (ℕ × ℕ) :=
  (numericPortTable code.2.1).mapIdx fun edge _ =>
    (numericMapFaceIdentifierProgram.run
        ((numericRawRotationTable code,
          numericRawPairingTable code), 2 * edge),
     numericMapFaceIdentifierProgram.run
        ((numericRawRotationTable code,
          numericRawPairingTable code), 2 * edge + 1))

/-- A standard polynomial-time TM2 produces every numeric face
endpoint pair from a proof-free bipartite code. -/
noncomputable def numericRawFaceEndpointPairsProgram :
    Program NumericCode (List (ℕ × ℕ))
      numericCodeBitEncoding LNN := by
  let left : Program _ _ numericCodeBitEncoding
      (listBitEncoding numericRowBitEncoding) :=
    numericSideProgram false
  let ports : Program _ _ numericCodeBitEncoding
      (listBitEncoding Port) :=
    numericPortTableProgram.comp left
  let indexed : Program _ _ numericCodeBitEncoding
      (listBitEncoding IndexedPort) :=
    (enumerateFramedList Port).comp ports
  exact (retainedWordRow
    numericRawFaceEndpointAtProgram).comp
      (numericRawMapTablesProgram.fanout indexed)

/-- `numericRawFaceEndpointPairsProgram` computes `numericRawFaceEndpointPairs`. -/
@[simp] theorem numericRawFaceEndpointPairsProgram_run
    (code : NumericCode) :
    numericRawFaceEndpointPairsProgram.run code =
      numericRawFaceEndpointPairs code := by
  simp [numericRawFaceEndpointPairsProgram,
    numericRawFaceEndpointPairs,
    numericRawMapTablesProgram_run,
    numericPortTableProgram_run,
    numericSideProgram, List.mapIdx_eq_ofFn]
  funext i
  simp [Function.comp_apply,
    numericRawFaceEndpointAtProgram_run]

/-- Exact-byte transport from the dependent RawCode input. -/
noncomputable def rawCodeFaceEndpointPairsProgram :
    Program RawCode (List (ℕ × ℕ))
      rawCodeBitEncoding LNN where
  run code := numericRawFaceEndpointPairsProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericRawFaceEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericRawFaceEndpointPairsProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericRawFaceEndpointPairsProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction := numericRawFaceEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericRawFaceEndpointPairsProgram.run code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericRawFaceEndpointPairsProgram.polytime

/-- The face endpoints program computes the face endpoint pairs of the numeric code. -/
@[simp] theorem rawCodeFaceEndpointPairsProgram_run
    (code : RawCode) :
    rawCodeFaceEndpointPairsProgram.run code =
      numericRawFaceEndpointPairs code.toNumeric := by
  exact numericRawFaceEndpointPairsProgram_run code.toNumeric

end SymPlGH.Bridge
