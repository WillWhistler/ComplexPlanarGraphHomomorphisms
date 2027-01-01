module

public import SymPlGH.Problem.Matching.MatchingRawCodeFacePrograms
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Face-incidence endpoints directly from a matching RawCode

The ordered edge list for finite face-parity elimination has one pair per
right matching row. Entry `i` contains the canonical face IDs of darts
`2i` and `2i+1`. The following program constructs that list on the
official RawCode encoding, retaining the right-row order exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_matchingRawCodeFaceEndpointPairs := natBitEncoding
abbrev pairN_matchingRawCodeFaceEndpointPairs := prodBitEncoding N_matchingRawCodeFaceEndpointPairs N_matchingRawCodeFaceEndpointPairs
abbrev natRow_matchingRawCodeFaceEndpointPairs := listBitEncoding N_matchingRawCodeFaceEndpointPairs
abbrev numericMapEncoding_matchingRawCodeFaceEndpointPairs :=
  prodBitEncoding natRow_matchingRawCodeFaceEndpointPairs natRow_matchingRawCodeFaceEndpointPairs
abbrev MatchingRawCodeFaceEndpointPairs.indexedRowEncoding :=
  prodBitEncoding N_matchingRawCodeFaceEndpointPairs numericRowBitEncoding
open MatchingRawCodeFaceEndpointPairs
abbrev endpointInputEncoding :=
  prodBitEncoding numericMapEncoding_matchingRawCodeFaceEndpointPairs indexedRowEncoding

/-- One numeric endpoint pair from an indexed right row and the two graph
map tables. -/
noncomputable def numericMatchingFaceEndpointAtProgram :
    Program ((List ℕ × List ℕ) × (ℕ × NumericRow))
      (ℕ × ℕ) endpointInputEncoding pairN_matchingRawCodeFaceEndpointPairs := by
  let tables : Program _ _ endpointInputEncoding
      numericMapEncoding_matchingRawCodeFaceEndpointPairs :=
    projectFirst numericMapEncoding_matchingRawCodeFaceEndpointPairs indexedRowEncoding
  let indexed : Program _ _ endpointInputEncoding
      indexedRowEncoding :=
    projectSecond numericMapEncoding_matchingRawCodeFaceEndpointPairs indexedRowEncoding
  let row : Program _ _ endpointInputEncoding N_matchingRawCodeFaceEndpointPairs :=
    (projectFirst N_matchingRawCodeFaceEndpointPairs numericRowBitEncoding).comp indexed
  let even : Program _ _ endpointInputEncoding N_matchingRawCodeFaceEndpointPairs :=
    add.comp (row.fanout row)
  let odd : Program _ _ endpointInputEncoding N_matchingRawCodeFaceEndpointPairs :=
    twoMulAddOne.comp row
  let source : Program _ _ endpointInputEncoding N_matchingRawCodeFaceEndpointPairs :=
    numericMapFaceIdentifierProgram.comp
      (tables.fanout even)
  let target : Program _ _ endpointInputEncoding N_matchingRawCodeFaceEndpointPairs :=
    numericMapFaceIdentifierProgram.comp
      (tables.fanout odd)
  exact source.fanout target

/-- For one right row, the face endpoint program returns the face identifiers of the row's two
    darts. -/
@[simp] theorem numericMatchingFaceEndpointAtProgram_run
    (tables : List ℕ × List ℕ)
    (row : ℕ) (entry : NumericRow) :
    numericMatchingFaceEndpointAtProgram.run
      (tables, (row, entry)) =
        (numericMapFaceIdentifierProgram.run
          (tables, 2 * row),
         numericMapFaceIdentifierProgram.run
          (tables, 2 * row + 1)) := by
  simp [numericMatchingFaceEndpointAtProgram,
    Nat.two_mul]

/-- The two numeric graph-map tables printed from a numeric RawCode. -/
noncomputable def numericMatchingGraphMapTablesProgram :
    Program NumericCode (List ℕ × List ℕ)
      numericCodeBitEncoding numericMapEncoding_matchingRawCodeFaceEndpointPairs :=
  numericMatchingGraphRotationTableProgram.fanout
    numericCodeMatchingPairingTableProgram

/-- Running `numericMatchingGraphMapTablesProgram` on `code` returns
    `(numericMatchingGraphRotationTableProgram.run code, numericCodeMatchingPairingTableProgram.run
    code)`. -/
@[simp] theorem numericMatchingGraphMapTablesProgram_run
    (code : NumericCode) :
    numericMatchingGraphMapTablesProgram.run code =
      (numericMatchingGraphRotationTableProgram.run code,
        numericCodeMatchingPairingTableProgram.run code) :=
  rfl

/-- Standard TM2 producer for the right-row ordered face-incidence edge
list, starting from the proof-free numeric code. -/
noncomputable def numericMatchingFaceEndpointPairsProgram :
    Program NumericCode (List (ℕ × ℕ))
      numericCodeBitEncoding
      (listBitEncoding pairN_matchingRawCodeFaceEndpointPairs) := by
  let right : Program _ _ numericCodeBitEncoding
      (listBitEncoding numericRowBitEncoding) :=
    numericSideProgram true
  let indexed : Program _ _ numericCodeBitEncoding
      (listBitEncoding indexedRowEncoding) :=
    (enumerateFramedList numericRowBitEncoding).comp right
  exact (retainedWordRow numericMatchingFaceEndpointAtProgram).comp
    (numericMatchingGraphMapTablesProgram.fanout indexed)

/-- The face endpoint pairs program applies the per-row face endpoint program to every right row of
    the code. -/
theorem numericMatchingFaceEndpointPairsProgram_run
    (code : NumericCode) :
    numericMatchingFaceEndpointPairsProgram.run code =
      code.2.2.mapIdx fun row entry =>
        numericMatchingFaceEndpointAtProgram.run
          (numericMatchingGraphMapTablesProgram.run code,
            (row, entry)) := by
  simp only [numericMatchingFaceEndpointPairsProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run,
    enumerateFramedList_run]
  simp only [numericSideProgram,
    Program.comp_run,
    projectSecond_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- Exact-byte transport to the official dependent RawCode input. -/
noncomputable def rawCodeMatchingFaceEndpointPairsProgram :
    Program RawCode (List (ℕ × ℕ))
      rawCodeBitEncoding
      (listBitEncoding pairN_matchingRawCodeFaceEndpointPairs) where
  run code := numericMatchingFaceEndpointPairsProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericMatchingFaceEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericMatchingFaceEndpointPairsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericMatchingFaceEndpointPairsProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericMatchingFaceEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericMatchingFaceEndpointPairsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericMatchingFaceEndpointPairsProgram.polytime

/-- For valid matching codes the printed pairs are exactly the source and
target numeric faces used by the finite orientation equations. -/
theorem rawCodeMatchingFaceEndpointPairs_graphMap
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    rawCodeMatchingFaceEndpointPairsProgram.run code =
      List.ofFn (fun row : Fin code.right.length =>
        ((matchingNumericFaceSource
            degrees weights code hcode row).val.val,
         (matchingNumericFaceTarget
            degrees weights code hcode row).val.val)) := by
  change numericMatchingFaceEndpointPairsProgram.run
      code.toNumeric = _
  rw [numericMatchingFaceEndpointPairsProgram_run]
  change (code.right.map Row.toNumeric).mapIdx
      (fun row entry =>
        numericMatchingFaceEndpointAtProgram.run
          (numericMatchingGraphMapTablesProgram.run
            code.toNumeric, (row, entry))) = _
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_map]
  congr 1
  funext row
  rw [numericMatchingFaceEndpointAtProgram_run]
  have htables :
      numericMatchingGraphMapTablesProgram.run
        code.toNumeric =
      rawCodeMatchingGraphMapTablesProgram.run code := by
    rfl
  rw [htables,
    rawCodeMatchingGraphMapTables_graphMap
      degrees weights code hcode]
  congr 1
  · simpa [finProdFinEquiv, Nat.two_mul] using
      encoded_matching_source_face
        degrees weights code hcode row
  · simpa [finProdFinEquiv, Nat.two_mul,
      Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      encoded_matching_target_face
        degrees weights code hcode row

/-- The machine prints one endpoint pair for each right matching row. -/
theorem rawCodeMatchingFaceEndpointPairs_length
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (rawCodeMatchingFaceEndpointPairsProgram.run code).length =
      code.right.length := by
  rw [rawCodeMatchingFaceEndpointPairs_graphMap
    degrees weights code hcode]
  simp

end SymPlGH.Problem.Matching
