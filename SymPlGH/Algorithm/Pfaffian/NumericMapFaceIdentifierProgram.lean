module

public import SymPlGH.Algorithm.Pfaffian.NumericMapFaceTableProgram

/-!
# Polynomial-time face identifier from a numbered map table pair

The program constructs `rotation ∘ pairing` as a complete framed table,
scans one full orbit from the requested dart, and returns its least number.
The semantic theorem identifies the result with `mapFaceId` for every
`MapCode`, with no well-formedness assumption needed for the computation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Source

abbrev NumericMapFaceIdentifierProgram.N := natBitEncoding
open NumericMapFaceIdentifierProgram
abbrev NumericMapFaceIdentifierProgram.natRow := listBitEncoding N
abbrev NumericMapFaceIdentifierProgram.numericMapEncoding := prodBitEncoding natRow natRow
abbrev faceRequestEncoding := prodBitEncoding numericMapEncoding N

/-- The numeric face identifier for a supplied framed rotation/pairing
table pair and a requested dart. -/
noncomputable def numericMapFaceIdentifierProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ
      faceRequestEncoding N := by
  let tables : Program _ _ faceRequestEncoding
      numericMapEncoding :=
    projectFirst numericMapEncoding N
  let dart : Program _ _ faceRequestEncoding N :=
    projectSecond numericMapEncoding N
  let faceTable : Program _ _ faceRequestEncoding natRow :=
    numericMapFaceTableProgram.comp tables
  exact numericOrbitIdentifierProgram.comp
    (faceTable.fanout dart)

/-- The face identifier of a dart is its orbit identifier under the face permutation. -/
@[simp] theorem numericMapFaceIdentifierProgram_run
    (tables : List ℕ × List ℕ) (dart : ℕ) :
    numericMapFaceIdentifierProgram.run
        (tables, dart) =
      numericOrbitIdentifierProgram.run
        (numericMapFaceTable tables, dart) := by
  simp [numericMapFaceIdentifierProgram,
    numericMapFaceTableProgram_run]

/-- The encoded face-identifier machine computes the identifier used by
the proof-side finite combinatorial map. -/
theorem numericMapFaceIdentifierProgram_mapFaceId
    (code : MapCode) (dart : Fin code.dartCount) :
    numericMapFaceIdentifierProgram.run
        ((numericSuccessorTable code.rotation,
          numericSuccessorTable code.pairing),
          dart.val) =
      (mapFaceId code dart).val := by
  rw [numericMapFaceIdentifierProgram_run,
    numericMapFaceTable_mapCode]
  exact numericOrbitIdentifierProgram_mapFaceId code dart

end SymPlGH.Algorithm.Pfaffian
