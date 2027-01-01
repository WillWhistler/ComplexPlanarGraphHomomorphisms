module

public import SymPlGH.Problem.Planar.PlanarThreeColouringFusedAnchorNumberedGraph
public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverPublicSplice
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder
public import SymPlGH.Problem.Counting.CountingCircuitFieldsSerializer
public import SymPlGH.Problem.Counting.CountingOneInThreeHardness
public import SymPlGH.Complexity.EncodingTransport
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid numeric writer for the fused-anchor graph

This module builds the complete numeric endpoint stream from the
public unary-width and clause triples of a positive one-in-three
formula. The source representation is parsed by its actual public
word scanner. Every arithmetic and row operation is a proof-carrying
standard-TM2 `Program`.
-/

@[expose] public section

namespace SymPlGH.Problem.FusedAnchorGraphWriter

open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planarThreeColouringFusedAnchorGraphWriter := natBitEncoding
abbrev Row_planarThreeColouringFusedAnchorGraphWriter := listBitEncoding N_planarThreeColouringFusedAnchorGraphWriter
abbrev PlanarThreeColouringFusedAnchorGraphWriter.NN := prodBitEncoding N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter
open PlanarThreeColouringFusedAnchorGraphWriter
abbrev PlanarThreeColouringFusedAnchorGraphWriter.Clause := ℕ × ℕ × ℕ
abbrev PlanarThreeColouringFusedAnchorGraphWriter.Triple := prodBitEncoding N_planarThreeColouringFusedAnchorGraphWriter NN
abbrev PlanarThreeColouringFusedAnchorGraphWriter.Clauses := listBitEncoding Triple
noncomputable abbrev U_planarThreeColouringFusedAnchorGraphWriter := ThreeCNF.bitizedUnaryCountEncoding
noncomputable abbrev PlanarThreeColouringFusedAnchorGraphWriter.Source :=
  OneInThreePublicEncoding.bitizedFields
abbrev PlanarThreeColouringFusedAnchorGraphWriter.LocalInput := prodBitEncoding NN Triple

noncomputable def PlanarThreeColouringFusedAnchorGraphWriter.width :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  (projectFirst N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter).comp (projectFirst NN Triple)

noncomputable def PlanarThreeColouringFusedAnchorGraphWriter.rowIndex :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  (projectSecond N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter).comp (projectFirst NN Triple)

noncomputable def PlanarThreeColouringFusedAnchorGraphWriter.clause :
    Program ((ℕ × ℕ) × Clause) Clause LocalInput Triple :=
  projectSecond NN Triple

noncomputable def clause0 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  (projectFirst N_planarThreeColouringFusedAnchorGraphWriter NN).comp clause

noncomputable def clause1 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  ((projectFirst N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter).comp (projectSecond N_planarThreeColouringFusedAnchorGraphWriter NN)).comp clause

noncomputable def clause2 :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  ((projectSecond N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter).comp (projectSecond N_planarThreeColouringFusedAnchorGraphWriter NN)).comp clause

noncomputable def PlanarThreeColouringFusedAnchorGraphWriter.addConstant (value : ℕ) :
    Program ℕ ℕ N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter :=
  add.comp ((Program.identity N_planarThreeColouringFusedAnchorGraphWriter).fanout (constant N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter value))

noncomputable def privateBase :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  add.comp
    (((addConstant 3).comp width).fanout
      (multiplication.comp
        (rowIndex.fanout (constant LocalInput N_planarThreeColouringFusedAnchorGraphWriter 5))))

/-- Source numeric index of one local clause vertex. -/
def rawClauseVertex (input : (ℕ × ℕ) × Clause)
    (index : Fin 11) : ℕ :=
  let n := input.1.1
  let row := input.1.2
  let cl := input.2
  match index.val with
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 3 + cl.1
  | 4 => 3 + cl.2.1
  | 5 => 3 + cl.2.2
  | k => 3 + n + row * 5 + (k - 6)

/-- Every one of the eleven local numeric vertex operations is an
actual finite composition of standard-TM2 arithmetic programs. -/
noncomputable def PlanarThreeColouringFusedAnchorGraphWriter.localVertex (index : Fin 11) :
    Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter :=
  if h : index.val < 3 then
    constant LocalInput N_planarThreeColouringFusedAnchorGraphWriter index.val
  else if h : index.val < 6 then
    (addConstant 3).comp
      ((![clause0, clause1, clause2] : Fin 3 →
        Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter)
          ⟨index.val - 3, by omega⟩)
  else
    (addConstant (index.val - 6)).comp privateBase

/-- The local vertex program numbers a clause vertex. -/
@[simp] theorem localVertex_run
    (input : (ℕ × ℕ) × Clause) (index : Fin 11) :
    (localVertex index).run input = rawClauseVertex input index := by
  fin_cases index <;>
    simp [localVertex, rawClauseVertex, privateBase,
      width, rowIndex, clause0, clause1, clause2,
      clause, addConstant, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The fixed 34 local endpoint printers, in the exact order of
`oneInThreeClauseEdge`. -/
noncomputable def localEdgePrograms :
    List (Program ((ℕ × ℕ) × Clause) ℕ LocalInput N_planarThreeColouringFusedAnchorGraphWriter) :=
  (List.finRange 17).flatMap fun edge =>
    [localVertex (oneInThreeClauseEdge edge).1,
     localVertex (oneInThreeClauseEdge edge).2]

/-- One physical clause row produces its 34 numeric endpoint values. -/
noncomputable def clauseEndpoints :
    Program ((ℕ × ℕ) × Clause) (List ℕ) LocalInput Row_planarThreeColouringFusedAnchorGraphWriter :=
  listFixedPrograms LocalInput N_planarThreeColouringFusedAnchorGraphWriter localEdgePrograms

/-- The endpoint numbers of the edges of a clause gadget, flattened. -/
def rawClauseEndpoints (input : (ℕ × ℕ) × Clause) : List ℕ :=
  (List.finRange 17).flatMap fun edge =>
    [rawClauseVertex input (oneInThreeClauseEdge edge).1,
     rawClauseVertex input (oneInThreeClauseEdge edge).2]

/-- The clause endpoints program writes the endpoints of one clause gadget. -/
@[simp] theorem clauseEndpoints_run (input : (ℕ × ℕ) × Clause) :
    clauseEndpoints.run input = rawClauseEndpoints input := by
  simp [clauseEndpoints, localEdgePrograms, rawClauseEndpoints,
    List.map_flatMap, localVertex_run]

/-- Guard each source variable by one edge to anchor vertex `1`.
The input width is unary, so every emitted vertex record is paid for. -/
noncomputable def guardEndpoints :
    Program ℕ (List ℕ) unaryNatBitEncoding Row_planarThreeColouringFusedAnchorGraphWriter :=
  (flattenFramedList N_planarThreeColouringFusedAnchorGraphWriter).comp
    ((mapFramedList
      (listFixedPrograms N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter [addConstant 3, constant N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter 1])).comp
        unaryRange)

/-- The guard endpoints join each variable vertex to the anchor. -/
@[simp] theorem guardEndpoints_run (n : ℕ) :
    guardEndpoints.run n =
      (List.range n).flatMap (fun index => [3 + index, 1]) := by
  simp only [guardEndpoints, Program.comp_run, flattenFramedList_run,
    mapFramedList_run, unaryRange_run, List.flatMap]
  congr 1
  apply List.map_congr_left
  intro index _
  simp [addConstant, Nat.add_comm]

/-- Enumerate the physical clause frames, retain the source width,
print each 34-endpoint local block, then flatten those blocks. -/
noncomputable def allClauseEndpoints :
    Program (ℕ × List Clause) (List ℕ)
      (prodBitEncoding N_planarThreeColouringFusedAnchorGraphWriter Clauses) Row_planarThreeColouringFusedAnchorGraphWriter :=
  (flattenFramedList N_planarThreeColouringFusedAnchorGraphWriter).comp
    ((retainedWordRow
      (clauseEndpoints.comp (associateLeftProduct N_planarThreeColouringFusedAnchorGraphWriter N_planarThreeColouringFusedAnchorGraphWriter Triple))).comp
      ((Program.identity N_planarThreeColouringFusedAnchorGraphWriter).parallel (enumerateFramedList Triple)))

/-- The clause endpoints of all clauses are concatenated. -/
@[simp] theorem allClauseEndpoints_run
    (n : ℕ) (clauses : List Clause) :
    allClauseEndpoints.run (n, clauses) =
      (clauses.mapIdx (fun row cl => rawClauseEndpoints ((n, row), cl))).flatten := by
  simp [allClauseEndpoints, List.mapIdx_eq_zipIdx_map,
    List.map_map, Function.comp_def]

/-- The exact numeric endpoint sequence emitted for a raw formula. -/
def rawEndpoints (input : ℕ × List Clause) : List ℕ :=
  [0, 1, 0, 2, 1, 2] ++
  (List.range input.1).flatMap (fun index => [3 + index, 1]) ++
  (input.2.mapIdx (fun row cl => rawClauseEndpoints ((input.1, row), cl))).flatten

/-- Produce the complete endpoint sequence from parsed fields. -/
noncomputable def parsedEndpoints :
    Program (ℕ × List Clause) (List ℕ)
      (prodBitEncoding U_planarThreeColouringFusedAnchorGraphWriter Clauses) Row_planarThreeColouringFusedAnchorGraphWriter := by
  let n := projectFirst U_planarThreeColouringFusedAnchorGraphWriter Clauses
  let clauses := projectSecond U_planarThreeColouringFusedAnchorGraphWriter Clauses
  let guards := guardEndpoints.comp (PublicUnaryCount.toFramed.comp n)
  let clauseBlocks :=
    allClauseEndpoints.comp
      ((PublicUnaryCount.toBinary.comp n).fanout clauses)
  let tail := (appendFramedList N_planarThreeColouringFusedAnchorGraphWriter).comp (guards.fanout clauseBlocks)
  let anchor := constant (prodBitEncoding U_planarThreeColouringFusedAnchorGraphWriter Clauses) Row_planarThreeColouringFusedAnchorGraphWriter [0, 1, 0, 2, 1, 2]
  exact (appendFramedList N_planarThreeColouringFusedAnchorGraphWriter).comp (anchor.fanout tail)

/-- The parsed endpoints program writes all endpoints. -/
@[simp] theorem parsedEndpoints_run (input : ℕ × List Clause) :
    parsedEndpoints.run input = rawEndpoints input := by
  rcases input with ⟨n, clauses⟩
  simp [parsedEndpoints, rawEndpoints]

/-- Source-paid endpoint writer, beginning at the actual public
positive-one-in-three formula word. -/
noncomputable def publicEndpoints :
    Program (ℕ × List Clause) (List ℕ) Source Row_planarThreeColouringFusedAnchorGraphWriter :=
  parsedEndpoints.comp OneInThreeCrossoverPublicSplice.formulaFields

/-- The public endpoints program writes all endpoints. -/
@[simp] theorem publicEndpoints_run (input : ℕ × List Clause) :
    publicEndpoints.run input = rawEndpoints input := by
  rcases input with ⟨n, clauses⟩
  simp [publicEndpoints]

/-- The public vertex count is written in unary. The five vertices
per clause are paid for by the fivefold use of the physical clause
count, itself obtained by scanning the framed clause list. -/
noncomputable def parsedVertexCount :
    Program (ℕ × List Clause) ℕ
      (prodBitEncoding U_planarThreeColouringFusedAnchorGraphWriter Clauses) U_planarThreeColouringFusedAnchorGraphWriter := by
  let n := PublicUnaryCount.toFramed.comp (projectFirst U_planarThreeColouringFusedAnchorGraphWriter Clauses)
  let m := (framedListLengthUnary Triple).comp
    (projectSecond U_planarThreeColouringFusedAnchorGraphWriter Clauses)
  let twoM := addUnary.comp (m.fanout m)
  let fourM := addUnary.comp (twoM.fanout twoM)
  let fiveM := addUnary.comp (fourM.fanout m)
  let base := addUnary.comp (n.fanout fiveM)
  let three := constant (prodBitEncoding U_planarThreeColouringFusedAnchorGraphWriter Clauses) unaryNatBitEncoding 3
  exact PublicUnaryCount.FramedToPublic.toPublic.comp
    (addUnary.comp (three.fanout base))

/-- The graph has three anchors, one vertex per variable and five per clause. -/
@[simp] theorem parsedVertexCount_run (input : ℕ × List Clause) :
    parsedVertexCount.run input = 3 + (input.1 + input.2.length * 5) := by
  rcases input with ⟨n, clauses⟩
  simp [parsedVertexCount]
  omega

/-- The complete graph fields from the exact public source word. -/
noncomputable def publicGraphFields :
    Program (ℕ × List Clause) (ℕ × List ℕ)
      Source (prodBitEncoding U_planarThreeColouringFusedAnchorGraphWriter Row_planarThreeColouringFusedAnchorGraphWriter) :=
  (parsedVertexCount.fanout parsedEndpoints).comp
    OneInThreeCrossoverPublicSplice.formulaFields

/-- The graph fields program writes the vertex count and the endpoints. -/
@[simp] theorem publicGraphFields_run (input : ℕ × List Clause) :
    publicGraphFields.run input =
      (3 + (input.1 + input.2.length * 5), rawEndpoints input) := by
  rcases input with ⟨n, clauses⟩
  simp [publicGraphFields]

/-- Print the official unary-count/numeric-endpoint graph word.
All intermediate data and the output are covered by structured
standard-TM2 polynomial-time certificates. -/
noncomputable def publicGraphWord :
    Program (ℕ × List Clause) (List Alphabet)
      Source alphabetWordBitEncoding :=
  (CircuitFieldsSerializer.pairWords.comp
    (CircuitFieldsSerializer.unaryWord.parallel
      CircuitFieldsSerializer.naturalListWord)).comp
        publicGraphFields

/-- The graph word program encodes the vertex count and endpoints. -/
@[simp] theorem publicGraphWord_run (input : ℕ × List Clause) :
    publicGraphWord.run input =
      encodePair ThreeCNF.encodeUnaryCount (encodeList encodeNat)
        (3 + (input.1 + input.2.length * 5), rawEndpoints input) := by
  rcases input with ⟨n, clauses⟩
  simp [publicGraphWord, publicGraphFields_run,
    CircuitFieldsSerializer.pairWords_run,
    CircuitFieldsSerializer.unaryWord,
    CircuitFieldsSerializer.naturalListWord, encodePair]

private theorem numeric_anchor
    (formula : PositiveOneInThreeCNF) (index : Fin 3) :
    (fusedAnchorNumericEquiv formula
      (.anchor formula index)).val = index.val := by
  change (Fin.castAdd
    (formula.varCount + formula.clauses.length * 5) index).val = index.val
  rfl

private theorem numeric_variable
    (formula : PositiveOneInThreeCNF)
    (index : Fin formula.varCount) :
    (fusedAnchorNumericEquiv formula
      (.varVertex formula index)).val = 3 + index.val := by
  change (Fin.natAdd 3
    (Fin.castAdd (formula.clauses.length * 5) index)).val =
      3 + index.val
  rfl

private theorem numeric_private
    (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (index : Fin 5) :
    (fusedAnchorNumericEquiv formula
      (.privateVertex formula row index)).val =
        3 + formula.varCount + row.val * 5 + index.val := by
  change (Fin.natAdd 3
    (Fin.natAdd formula.varCount (finProdFinEquiv (row, index)))).val =
      3 + formula.varCount + row.val * 5 + index.val
  simp [finProdFinEquiv]
  omega

private theorem numeric_clause_vertex
    (formula : PositiveOneInThreeCNF)
    (row : Fin formula.clauses.length) (index : Fin 11) :
    (fusedAnchorNumericEquiv formula
      (fusedAnchorClauseVertex formula row index)).val =
    rawClauseVertex
      ((formula.varCount, row.val),
        OneInThreeWordProgram.rawClause (formula.clauses.get row))
      index := by
  fin_cases index <;>
    simp [fusedAnchorClauseVertex, rawClauseVertex,
      PositiveOneInThreeCNF.rowVariable,
      OneInThreeWordProgram.rawClause,
      numeric_anchor, numeric_variable, numeric_private,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The structured writer's numeric endpoint stream is exactly the
canonical edge-list graph's official endpoint stream. -/
theorem rawEndpoints_typed (formula : PositiveOneInThreeCNF) :
    rawEndpoints
        (formula.varCount,
          formula.clauses.map OneInThreeWordProgram.rawClause) =
      (fusedAnchorNumberedGraph formula).numericEndpoints := by
  have hguard :
      (List.range formula.varCount).flatMap
          (fun index => [3 + index, 1]) =
        (List.finRange formula.varCount).flatMap
          (fun index => [3 + index.val, 1]) := by
    rw [← List.map_coe_finRange_eq_range]
    rw [List.flatMap_map]
  have hrows :
      ((formula.clauses.map OneInThreeWordProgram.rawClause).mapIdx
        (fun row cl => rawClauseEndpoints ((formula.varCount, row), cl))) =
      (List.finRange formula.clauses.length).map
        (fun row => rawClauseEndpoints
          ((formula.varCount, row.val),
            OneInThreeWordProgram.rawClause (formula.clauses.get row))) := by
    simp [List.mapIdx_eq_ofFn, List.ofFn_eq_map]
  simp [rawEndpoints, NumberedThreeColouringGraph.numericEndpoints,
    fusedAnchorNumberedGraph, fusedAnchorNumericEdges,
    fusedAnchorEdges, List.map_flatMap, List.flatMap_map,
    numeric_anchor, numeric_variable, hguard, hrows]
  change (List.finRange formula.clauses.length).flatMap
      (fun row => rawClauseEndpoints
        ((formula.varCount, row.val),
          OneInThreeWordProgram.rawClause (formula.clauses.get row))) = _
  rw [List.flatMap_assoc]
  apply List.flatMap_congr
  intro row _
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro edge _
  simp [numeric_clause_vertex]

/-- The full physical writer emits the exact official graph word,
including every isolated source variable and every repeated clause
occurrence. -/
theorem publicGraphWord_typed
    (formula : PositiveOneInThreeCNF) :
    publicGraphWord.run
      (formula.varCount,
        formula.clauses.map OneInThreeWordProgram.rawClause) =
      (fusedAnchorNumberedGraph formula).encode := by
  rw [publicGraphWord_run]
  simp [NumberedThreeColouringGraph.encode,
    fusedAnchorNumberedGraph_vertexCount,
    rawEndpoints_typed]

def PlanarThreeColouringFusedAnchorGraphWriter.rawFields (formula : PositiveOneInThreeCNF) :
    ℕ × List Clause :=
  (formula.varCount,
    formula.clauses.map OneInThreeWordProgram.rawClause)

theorem rawFields_encode (formula : PositiveOneInThreeCNF) :
    Source.encode (rawFields formula) =
      PositiveOneInThreeHardness.targetEncoding.encode formula := by
  have hword := OneInThreeWordProgram.word_typed formula
  have hfields : OneInThreePublicEncoding.fieldsWord
      (rawFields formula) = formula.encode := by
    change OneInThreeWordProgram.word.run
      (formula.varCount,
        formula.clauses.map OneInThreeWordProgram.rawClause) =
          formula.encode
    exact hword
  change encodeAlphabetWord
      (OneInThreePublicEncoding.fieldsWord (rawFields formula)) =
    encodeAlphabetWord formula.encode
  exact congrArg encodeAlphabetWord hfields

/-- The source-paid word writer transported to the actual typed
positive-one-in-three input and its official public encoding. -/
noncomputable def typedGraphWord :
    Program PositiveOneInThreeCNF (List Alphabet)
      PositiveOneInThreeHardness.targetEncoding
      alphabetWordBitEncoding := by
  let output := fun formula : PositiveOneInThreeCNF =>
    publicGraphWord.run (rawFields formula)
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields output rawFields_encode (fun _ => rfl)
        publicGraphWord.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields output rawFields_encode (fun _ => rfl)
        publicGraphWord.polytime }

/-- The writer program encodes the fused anchor numbered graph. -/
@[simp] theorem typedGraphWord_run (formula : PositiveOneInThreeCNF) :
    typedGraphWord.run formula =
      (fusedAnchorNumberedGraph formula).encode := by
  exact publicGraphWord_typed formula

end SymPlGH.Problem.FusedAnchorGraphWriter
