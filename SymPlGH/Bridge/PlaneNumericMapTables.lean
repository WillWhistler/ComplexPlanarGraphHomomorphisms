module

public import SymPlGH.Problem.Matching.MatchingGraphNumericPortSuccessor
public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Numeric dart tables for arbitrary bipartite RawCodes

Each physical edge contributes the left and right darts `2e` and
`2e+1`. A row-port lookup followed by cyclic successor computes the
rotation on either shore. These programs use the costed
numeric port-table and lookup machines; the left port table supplies
one physical driver entry per edge on well-formed codes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_planeNumericMapTables := natBitEncoding
abbrev PlaneNumericMapTables.LN := listBitEncoding N_planeNumericMapTables
open PlaneNumericMapTables
abbrev PlaneNumericMapTables.NN := prodBitEncoding N_planeNumericMapTables N_planeNumericMapTables
abbrev PlaneNumericMapTables.R := numericRowBitEncoding
abbrev PlaneNumericMapTables.LR := listBitEncoding R
abbrev PlaneNumericMapTables.Port := prodBitEncoding N_planeNumericMapTables NN
abbrev PlaneNumericMapTables.LP := listBitEncoding Port
abbrev PlaneNumericMapTables.IndexedPort := prodBitEncoding N_planeNumericMapTables Port
abbrev CodeIndexedPort :=
  prodBitEncoding numericCodeBitEncoding IndexedPort

/-- The total numeric rotation successor on one chosen shore. -/
def numericRawRotationAtSide (side : Bool)
    (code : NumericCode) (edge : ℕ) : ℕ :=
  let rows := if side then code.2.2 else code.2.1
  let port := numericPortLookup edge (numericPortTable rows)
  let next := numericNextPortEdge rows port
  2 * next + if side then 1 else 0

/-- Standard TM2 for one numeric rotation successor, with the shore
fixed when the program is built. -/
noncomputable def numericRawRotationAtSideProgram
    (side : Bool) :
    Program (NumericCode × ℕ) ℕ
      (prodBitEncoding numericCodeBitEncoding N_planeNumericMapTables) N_planeNumericMapTables := by
  let input := prodBitEncoding numericCodeBitEncoding N_planeNumericMapTables
  let code : Program _ _ input numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding N_planeNumericMapTables
  let edge : Program _ _ input N_planeNumericMapTables :=
    projectSecond numericCodeBitEncoding N_planeNumericMapTables
  let rows : Program _ _ input LR :=
    (numericSideProgram side).comp code
  let table : Program _ _ input LP :=
    numericPortTableProgram.comp rows
  let port : Program _ _ input Port :=
    numericPortLookupProgram.comp (edge.fanout table)
  let next : Program _ _ input N_planeNumericMapTables :=
    numericNextPortEdgeProgram.comp (rows.fanout port)
  let doubled : Program _ _ input N_planeNumericMapTables :=
    add.comp (next.fanout next)
  let rank : Program _ _ input N_planeNumericMapTables :=
    if side then successor.comp doubled else doubled
  exact rank.transport
    (fun input => numericRawRotationAtSide side input.1 input.2)
    (by
      rintro ⟨raw, physical⟩
      cases side <;>
        simp [numericRawRotationAtSide, rank, doubled,
          next, port, table, rows, code, edge,
          numericSideProgram, numericPortTableProgram_run,
          Nat.two_mul])

/-- `numericRawRotationAtSideProgram` computes `numericRawRotationAtSide`. -/
@[simp] theorem numericRawRotationAtSideProgram_run
    (side : Bool) (code : NumericCode) (edge : ℕ) :
    (numericRawRotationAtSideProgram side).run
        (code, edge) =
      numericRawRotationAtSide side code edge := rfl

/-- Turn a pair of numeric successors into a two-entry framed list. -/
noncomputable def numericPairToListProgram :
    Program (ℕ × ℕ) (List ℕ) NN LN :=
  (appendFramedList N_planeNumericMapTables).comp
    ((singletonFramedList N_planeNumericMapTables).parallel
      (singletonFramedList N_planeNumericMapTables))

/-- The pair program lists the two entries. -/
@[simp] theorem numericPairToListProgram_run
    (first second : ℕ) :
    numericPairToListProgram.run (first, second) =
      [first, second] := rfl


/-- Both rotation successors for one enumerated physical edge. -/
noncomputable def numericRawRotationBlockProgram :
    Program (NumericCode × (ℕ × NumericPortRecord))
      (List ℕ) CodeIndexedPort LN := by
  let code : Program _ _ CodeIndexedPort
      numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding IndexedPort
  let indexed : Program _ _ CodeIndexedPort
      IndexedPort :=
    projectSecond numericCodeBitEncoding IndexedPort
  let edge : Program _ _ CodeIndexedPort N_planeNumericMapTables :=
    (projectFirst N_planeNumericMapTables Port).comp indexed
  let request := code.fanout edge
  exact numericPairToListProgram.comp
    ((numericRawRotationAtSideProgram false).comp request |>.fanout
      ((numericRawRotationAtSideProgram true).comp request))

/-- The rotation block lists the rotation at the two darts of an edge. -/
@[simp] theorem numericRawRotationBlockProgram_run
    (code : NumericCode) (edge : ℕ)
    (record : NumericPortRecord) :
    numericRawRotationBlockProgram.run
        (code, (edge, record)) =
      [numericRawRotationAtSide false code edge,
       numericRawRotationAtSide true code edge] := by
  simp [numericRawRotationBlockProgram]


/-- The total rotation-table function, using one left port record as
one physical marker for each edge index. -/
def numericRawRotationTable (code : NumericCode) : List ℕ :=
  ((numericPortTable code.2.1).mapIdx fun edge _ =>
    [numericRawRotationAtSide false code edge,
     numericRawRotationAtSide true code edge]).flatten

/-- Standard polynomial-time numeric rotation-table producer. -/
noncomputable def numericRawRotationTableProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding LN := by
  let left : Program _ _ numericCodeBitEncoding LR :=
    numericSideProgram false
  let ports : Program _ _ numericCodeBitEncoding LP :=
    numericPortTableProgram.comp left
  let indexed : Program _ _ numericCodeBitEncoding
      (listBitEncoding IndexedPort) :=
    (enumerateFramedList Port).comp ports
  exact (flattenFramedList N_planeNumericMapTables).comp
    ((retainedWordRow numericRawRotationBlockProgram).comp
      ((Program.identity numericCodeBitEncoding).fanout indexed))

/-- The rotation table program computes the rotation table of a numeric code. -/
@[simp] theorem numericRawRotationTableProgram_run
    (code : NumericCode) :
    numericRawRotationTableProgram.run code =
      numericRawRotationTable code := by
  simp only [numericRawRotationTableProgram,
    numericRawRotationTable, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    flattenFramedList_run, retainedWordRow_run,
    enumerateFramedList_run, numericSideProgram,
    numericPortTableProgram_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1

/-- The edge crossing exchanges the two darts of every numbered edge. -/
def numericRawPairingTable (code : NumericCode) : List ℕ :=
  ((numericPortTable code.2.1).mapIdx fun edge _ =>
    [2 * edge + 1, 2 * edge]).flatten

/-- Standard TM2 for the two crossing-table entries at one edge. -/
noncomputable def numericRawPairingBlockProgram :
    Program (ℕ × NumericPortRecord) (List ℕ)
      IndexedPort LN := by
  let index : Program _ _ IndexedPort N_planeNumericMapTables :=
    projectFirst N_planeNumericMapTables Port
  let doubled : Program _ _ IndexedPort N_planeNumericMapTables :=
    add.comp (index.fanout index)
  let odd : Program _ _ IndexedPort N_planeNumericMapTables :=
    successor.comp doubled
  exact numericPairToListProgram.comp
    (odd.fanout doubled)

/-- The pairing block of edge `e` is `[2 e + 1, 2 e]`. -/
@[simp] theorem numericRawPairingBlockProgram_run
    (edge : ℕ) (record : NumericPortRecord) :
    numericRawPairingBlockProgram.run (edge, record) =
      [2 * edge + 1, 2 * edge] := by
  simp [numericRawPairingBlockProgram, Nat.two_mul]

/-- Standard polynomial-time numeric pairing-table producer. -/
noncomputable def numericRawPairingTableProgram :
    Program NumericCode (List ℕ)
      numericCodeBitEncoding LN := by
  let left : Program _ _ numericCodeBitEncoding LR :=
    numericSideProgram false
  let ports : Program _ _ numericCodeBitEncoding LP :=
    numericPortTableProgram.comp left
  let indexed : Program _ _ numericCodeBitEncoding
      (listBitEncoding IndexedPort) :=
    (enumerateFramedList Port).comp ports
  exact (flattenFramedList N_planeNumericMapTables).comp
    (mapFramedList numericRawPairingBlockProgram |>.comp indexed)

/-- The pairing table program computes the pairing table of a numeric code. -/
@[simp] theorem numericRawPairingTableProgram_run
    (code : NumericCode) :
    numericRawPairingTableProgram.run code =
      numericRawPairingTable code := by
  simp only [numericRawPairingTableProgram,
    numericRawPairingTable, Program.comp_run,
    flattenFramedList_run, mapFramedList_run,
    enumerateFramedList_run, numericSideProgram,
    numericPortTableProgram_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1
  congr 1
  funext edge
  exact numericRawPairingBlockProgram_run edge.val _

/-- Both numeric dart tables, in the format consumed by the
polynomial-time face-orbit identifier machine. -/
noncomputable def numericRawMapTablesProgram :
    Program NumericCode (List ℕ × List ℕ)
      numericCodeBitEncoding (prodBitEncoding LN LN) :=
  numericRawRotationTableProgram.fanout
    numericRawPairingTableProgram

/-- The map tables program computes the rotation and pairing tables of the numeric code. -/
@[simp] theorem numericRawMapTablesProgram_run
    (code : NumericCode) :
    numericRawMapTablesProgram.run code =
      (numericRawRotationTable code,
        numericRawPairingTable code) := by
  simp [numericRawMapTablesProgram]

end SymPlGH.Bridge
