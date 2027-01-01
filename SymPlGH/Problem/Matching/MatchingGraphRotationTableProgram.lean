module

public import SymPlGH.Problem.Matching.MatchingGraphNumericRightFlag

/-!
# Polynomial-time matching graph rotation table

The graph dart numbered `2i+j` belongs to right row `i`, port `j`.
Vertex rotation follows its edge label to the unique left port, advances
cyclically within that left row, then follows the new edge label back to a
right row and flag. Every step uses a certified structured TM2 program.
The complete table scans one dart per physical entry in the already
certified pairing table.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev MatchingGraphRotationTableProgram.N := natBitEncoding
open MatchingGraphRotationTableProgram
abbrev MatchingGraphRotationTableProgram.pairN := prodBitEncoding N N
abbrev MatchingGraphRotationTableProgram.numericRowsEncoding :=
  listBitEncoding numericRowBitEncoding
abbrev codeAndDartEncoding :=
  prodBitEncoding numericCodeBitEncoding N

/-- Total numeric vertex rotation at one possibly malformed dart. -/
def numericMatchingGraphRotationAt
    (code : NumericCode) (dart : ℕ) : ℕ :=
  let right := code.2.2
  let left := code.2.1
  let row := right[dart / 2]?.getD (0, [])
  let edge := row.2[dart % 2]?.getD 0
  let leftPosition := numericPortLookup edge
    (numericPortTable left)
  let nextEdge := numericNextPortEdge left leftPosition
  numericRightFlagOfEdge right nextEdge

/-- Standard polynomial-time TM2 for one numeric matching graph
rotation successor. -/
noncomputable def numericMatchingGraphRotationAtProgram :
    Program (NumericCode × ℕ) ℕ
      codeAndDartEncoding N := by
  let code : Program _ _ codeAndDartEncoding
      numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N
  let dart : Program _ _ codeAndDartEncoding N :=
    projectSecond numericCodeBitEncoding N
  let left : Program _ _ codeAndDartEncoding
      numericRowsEncoding :=
    (numericSideProgram false).comp code
  let right : Program _ _ codeAndDartEncoding
      numericRowsEncoding :=
    (numericSideProgram true).comp code
  let divisor : Program _ _ codeAndDartEncoding N :=
    constant codeAndDartEncoding N 2
  let rowAndFlag : Program _ _ codeAndDartEncoding pairN :=
    naturalDivMod.comp (dart.fanout divisor)
  let rowIndex : Program _ _ codeAndDartEncoding N :=
    (projectFirst N N).comp rowAndFlag
  let flagIndex : Program _ _ codeAndDartEncoding N :=
    (projectSecond N N).comp rowAndFlag
  let rightRow : Program _ _ codeAndDartEncoding
      numericRowBitEncoding :=
    (selectFramedListGetD numericRowBitEncoding
      (0, [])).comp (rowIndex.fanout right)
  let rightPorts : Program _ _ codeAndDartEncoding
      (listBitEncoding N) :=
    (projectSecond N (listBitEncoding N)).comp rightRow
  let edge : Program _ _ codeAndDartEncoding N :=
    (selectFramedListGetD N 0).comp
      (flagIndex.fanout rightPorts)
  let leftTable : Program _ _ codeAndDartEncoding
      (listBitEncoding (prodBitEncoding N pairN)) :=
    numericPortTableProgram.comp left
  let leftPosition : Program _ _ codeAndDartEncoding
      (prodBitEncoding N pairN) :=
    numericPortLookupProgram.comp
      (edge.fanout leftTable)
  let nextEdge : Program _ _ codeAndDartEncoding N :=
    numericNextPortEdgeProgram.comp
      (left.fanout leftPosition)
  exact numericRightFlagOfEdgeProgram.comp
    (right.fanout nextEdge)

/-- Running `numericMatchingGraphRotationAtProgram` on `(code, dart)` returns
    `numericMatchingGraphRotationAt code dart`. -/
@[simp] theorem numericMatchingGraphRotationAtProgram_run
    (code : NumericCode) (dart : ℕ) :
    numericMatchingGraphRotationAtProgram.run
        (code, dart) =
      numericMatchingGraphRotationAt code dart := by
  simp [numericMatchingGraphRotationAtProgram,
    numericMatchingGraphRotationAt,
    numericPortTableProgram_run, numericSideProgram]

/-- Apply one rotation successor to the index of an enumerated dart. -/
noncomputable def numericIndexedGraphRotationProgram :
    Program (NumericCode × (ℕ × ℕ)) ℕ
      (prodBitEncoding numericCodeBitEncoding pairN) N := by
  let code : Program _ _ _ numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding pairN
  let indexed : Program _ _ _ pairN :=
    projectSecond numericCodeBitEncoding pairN
  let dart : Program _ _ _ N :=
    (projectFirst N N).comp indexed
  exact numericMatchingGraphRotationAtProgram.comp
    (code.fanout dart)

/-- Running `numericIndexedGraphRotationProgram` on `(code, (dart, value))` returns
    `numericMatchingGraphRotationAt code dart`. -/
@[simp] theorem numericIndexedGraphRotationProgram_run
    (code : NumericCode) (dart value : ℕ) :
    numericIndexedGraphRotationProgram.run
        (code, (dart, value)) =
      numericMatchingGraphRotationAt code dart := by
  simp [numericIndexedGraphRotationProgram]

/-- Compute one rotation-table entry per physical matching graph dart. -/
noncomputable def numericMatchingGraphRotationTableProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding (listBitEncoding N) := by
  let pairing := numericCodeMatchingPairingTableProgram
  let indexed : Program _ _ numericCodeBitEncoding
      (listBitEncoding pairN) :=
    (enumerateFramedList N).comp pairing
  exact (retainedWordRow numericIndexedGraphRotationProgram).comp
    ((Program.identity numericCodeBitEncoding).fanout indexed)

/-- The rotation table program computes the matching rotation table. -/
theorem numericMatchingGraphRotationTableProgram_run
    (code : NumericCode) :
    numericMatchingGraphRotationTableProgram.run code =
      (numericMatchingPairingTable code.2.2).mapIdx
        fun dart _ =>
          numericMatchingGraphRotationAt code dart := by
  simp only [numericMatchingGraphRotationTableProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    enumerateFramedList_run,
    numericCodeMatchingPairingTableProgram_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1
  funext dart
  exact numericIndexedGraphRotationProgram_run
    code dart.val _

/-- Exact-byte transport to the dependent RawCode input. -/
noncomputable def rawCodeMatchingGraphRotationTableProgram :
    Program RawCode (List ℕ)
      rawCodeBitEncoding (listBitEncoding N) where
  run code := numericMatchingGraphRotationTableProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericMatchingGraphRotationTableProgram.run)
      (function := fun code : RawCode =>
        numericMatchingGraphRotationTableProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericMatchingGraphRotationTableProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericMatchingGraphRotationTableProgram.run)
      (function := fun code : RawCode =>
        numericMatchingGraphRotationTableProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericMatchingGraphRotationTableProgram.polytime

end SymPlGH.Problem.Matching
