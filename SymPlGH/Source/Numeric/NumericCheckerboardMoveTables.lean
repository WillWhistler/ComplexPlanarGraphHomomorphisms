module

public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram
public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram

/-!
# The numbered rows used by the checkerboard reduction moves

Read the original rotation and edge pairing. Compute the face
successor and both orbit identifier rows once in dart order.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian

abbrev NatRow := listBitEncoding natBitEncoding

/-- The input rows are the original vertex rotation and edge pairing. -/
abbrev NumericCheckerboardMap := List ℕ × List ℕ

/-- The bit encoding of numeric maps: a rotation row and a pairing row. -/
abbrev numericCheckerboardMapBits := prodBitEncoding NatRow NatRow

/-- Keep the original two rows, followed by face successors, vertex
identifiers, and face identifiers. -/
abbrev NumericCheckerboardMoveTables :=
  NumericCheckerboardMap × (List ℕ × (List ℕ × List ℕ))

/-- The bit encoding of the move tables. -/
abbrev numericCheckerboardMoveTablesBits : BitEncoding NumericCheckerboardMoveTables :=
  prodBitEncoding numericCheckerboardMapBits (prodBitEncoding NatRow (prodBitEncoding NatRow NatRow))

namespace NumericCheckerboardMoveTables

/-- The rotation row of the move tables. -/
abbrev rotation (tables : NumericCheckerboardMoveTables) : List ℕ := tables.1.1
/-- The pairing row of the move tables. -/
abbrev pairing (tables : NumericCheckerboardMoveTables) : List ℕ := tables.1.2
/-- The face row of the move tables. -/
abbrev face (tables : NumericCheckerboardMoveTables) : List ℕ := tables.2.1
/-- The vertex identifier row of the move tables. -/
abbrev vertexId (tables : NumericCheckerboardMoveTables) : List ℕ := tables.2.2.1
/-- The face identifier row of the move tables. -/
abbrev faceId (tables : NumericCheckerboardMoveTables) : List ℕ := tables.2.2.2

end NumericCheckerboardMoveTables

/-- Populate both complete orbit rows using the same bounded orbit
identifier on the rotation and face successor tables. -/
noncomputable def numericCheckerboardMoveTablesProgram :
    Program NumericCheckerboardMap NumericCheckerboardMoveTables
      numericCheckerboardMapBits numericCheckerboardMoveTablesBits := by
  let source := Program.identity numericCheckerboardMapBits
  let prepared := source.fanout numericMapFaceTableProgram
  let original := projectFirst numericCheckerboardMapBits NatRow
  let rotation := (projectFirst NatRow NatRow).comp original
  let face := projectSecond numericCheckerboardMapBits NatRow
  let vertexId := numericVertexAllIdentifiers.comp rotation
  let faceId := numericVertexAllIdentifiers.comp face
  exact (original.fanout (face.fanout (vertexId.fanout faceId))).comp prepared

/-- The move tables program writes the tables, face table and vertex identifiers. -/
@[simp] theorem numericCheckerboardMoveTablesProgram_run (tables : NumericCheckerboardMap) :
    numericCheckerboardMoveTablesProgram.run tables =
      (tables,(numericMapFaceTable tables,(numericVertexAllIdentifiers.run tables.1,
        numericVertexAllIdentifiers.run (numericMapFaceTable tables)))) := by
  simp only [numericCheckerboardMoveTablesProgram,Program.comp_run,Program.fanout_run,
    Program.identity_run,projectFirst_run,projectSecond_run,numericMapFaceTableProgram_run]

private theorem allIdentifiers_eq {n : ℕ} (step : Fin n → Fin n) :
    numericVertexAllIdentifiers.run (numericSuccessorTable step) =
      numericSuccessorTable (permutationOrbitId step) := by
  rw [numericVertexAllIdentifiers_run,List.mapIdx_eq_ofFn,numericSuccessorTable_length]
  unfold numericSuccessorTable
  congr 1
  funext dart
  exact numericOrbitIdentifierProgram_permutation step dart

/-- The numbered move tables agree with the literal map code on
every successor and every orbit identifier. -/
theorem numericCheckerboardMoveTablesProgram_mapCode (code : MapCode) :
    numericCheckerboardMoveTablesProgram.run
      (numericSuccessorTable code.rotation,numericSuccessorTable code.pairing) =
      ((numericSuccessorTable code.rotation,numericSuccessorTable code.pairing),
        (numericSuccessorTable code.faceRotation,
          (numericSuccessorTable (permutationOrbitId code.rotation),
            numericSuccessorTable (permutationOrbitId code.faceRotation)))) := by
  rw [numericCheckerboardMoveTablesProgram_run,numericMapFaceTable_mapCode,allIdentifiers_eq,allIdentifiers_eq]

end SymPlGH.Source
