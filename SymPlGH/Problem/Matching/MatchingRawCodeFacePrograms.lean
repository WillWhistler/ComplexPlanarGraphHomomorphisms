module

public import SymPlGH.Problem.Matching.MatchingGraphRotationTableBridge
public import SymPlGH.Problem.Matching.MatchingEncodedFaceIdentifierBridge

/-!
# Certified face identifiers directly from a matching RawCode

The matching graph map tables can be generated from the RawCode without
supplying a proof-side `MapCode` as machine input. Composing their two
standard TM2 producers with the numeric face programs gives polynomial
time programs on the official dependent RawCode encoding. The correctness
theorems require a well-formed matching-palette code, but the programs
are total on all RawCodes.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingRawCodeFacePrograms := natBitEncoding
abbrev natRow_matchingRawCodeFacePrograms := listBitEncoding N_matchingRawCodeFacePrograms
abbrev numericMapEncoding_matchingRawCodeFacePrograms :=
  prodBitEncoding natRow_matchingRawCodeFacePrograms natRow_matchingRawCodeFacePrograms

/-- Rotation and pairing dart tables of the graph map represented by a
matching Holant RawCode. -/
noncomputable def rawCodeMatchingGraphMapTablesProgram :
    Program RawCode (List ℕ × List ℕ)
      rawCodeBitEncoding numericMapEncoding_matchingRawCodeFacePrograms :=
  rawCodeMatchingGraphRotationTableProgram.fanout
    rawCodeMatchingPairingTableProgram

/-- Running `rawCodeMatchingGraphMapTablesProgram` on `code` returns
    `(rawCodeMatchingGraphRotationTableProgram.run code, rawCodeMatchingPairingTableProgram.run
    code)`. -/
@[simp] theorem rawCodeMatchingGraphMapTablesProgram_run
    (code : RawCode) :
    rawCodeMatchingGraphMapTablesProgram.run code =
      (rawCodeMatchingGraphRotationTableProgram.run code,
        rawCodeMatchingPairingTableProgram.run code) :=
  rfl

/-- On a well-formed matching code, the two printed numeric lists are
exactly the two permutations of the semantic graph map. -/
theorem rawCodeMatchingGraphMapTables_graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    rawCodeMatchingGraphMapTablesProgram.run code =
      (numericSuccessorTable
        (graphMap degrees weights code hcode).rotation,
       numericSuccessorTable
        (graphMap degrees weights code hcode).pairing) := by
  simp only [rawCodeMatchingGraphMapTablesProgram_run,
    rawCodeMatchingGraphRotationTable_graphMap
      degrees weights code hcode,
    rawCodeMatchingPairingTable_graphMap
      degrees weights code hcode]

/-- A duplicate-free list of exactly the canonical graph faces. -/
noncomputable def rawCodeMatchingFaceRepresentativeProgram :
    Program RawCode (List ℕ)
      rawCodeBitEncoding natRow_matchingRawCodeFacePrograms :=
  numericMapFaceRepresentativeProgram.comp
    rawCodeMatchingGraphMapTablesProgram

/-- Every face of the graph map of a well-formed code has its representative in the output of the
    face representative program. -/
theorem rawCodeMatchingFaceRepresentatives_complete
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (face : NumericFace
      (graphMap degrees weights code hcode)) :
    face.val.val ∈
      rawCodeMatchingFaceRepresentativeProgram.run code := by
  rw [rawCodeMatchingFaceRepresentativeProgram,
    Program.comp_run,
    rawCodeMatchingGraphMapTables_graphMap
      degrees weights code hcode]
  exact encodedMatchingFaceRepresentatives_complete
    degrees weights code hcode face

/-- The printed representatives are precisely the fixed points of the
semantic canonical face-ID operation. -/
theorem rawCodeMatchingFaceRepresentatives_mem_iff
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (value : ℕ) :
    value ∈ rawCodeMatchingFaceRepresentativeProgram.run code ↔
      ∃ dart : Fin (code.right.length * 2),
        dart.val = value ∧
          mapFaceId (graphMap degrees weights code hcode) dart =
            dart := by
  rw [rawCodeMatchingFaceRepresentativeProgram,
    Program.comp_run,
    rawCodeMatchingGraphMapTables_graphMap
      degrees weights code hcode]
  exact mem_numericMapFaceRepresentativeProgram_mapCode
    (graphMap degrees weights code hcode) value

end SymPlGH.Problem.Matching
