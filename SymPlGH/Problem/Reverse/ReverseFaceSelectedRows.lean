module

public import SymPlGH.Problem.Reverse.ReverseFaceEmitter
public import SymPlGH.Problem.Selected.SelectedFaceRecord
public import SymPlGH.Problem.Numbered.NumberedSelectedCheckerboardProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopProgram

/-!
# The reverse-face rows of the actual numbered checkerboard

Each visit reads one original edge address and its arrival endpoint.
The sign is read at the printed successor, where the next old edge
leaves that vertex. Loops keep both original endpoint occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.ProjectingSpider

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Source
open SymPlGH.Record PlanarCounting.Statement SymPlGH.Algorithm.Pfaffian

abbrev N_reverseFaceSelectedRows := natBitEncoding
abbrev U_reverseFaceSelectedRows := unaryNatBitEncoding
abbrev B_reverseFaceSelectedRows := boolBitEncoding
abbrev L_reverseFaceSelectedRows := listBitEncoding N_reverseFaceSelectedRows
abbrev ReverseFaceSelectedRows.Signs := listBitEncoding B_reverseFaceSelectedRows
open ReverseFaceSelectedRows
abbrev Edge_reverseFaceSelectedRows := prodBitEncoding N_reverseFaceSelectedRows N_reverseFaceSelectedRows
abbrev Edges_reverseFaceSelectedRows := listBitEncoding Edge_reverseFaceSelectedRows
abbrev ReverseFaceSelectedRows.Visit := prodBitEncoding N_reverseFaceSelectedRows (prodBitEncoding N_reverseFaceSelectedRows B_reverseFaceSelectedRows)
private abbrev Row := listBitEncoding Visit
private abbrev Rows := listBitEncoding Row
private abbrev Darts := listBitEncoding L_reverseFaceSelectedRows
abbrev Context_reverseFaceSelectedRows := prodBitEncoding (prodBitEncoding Edges_reverseFaceSelectedRows Signs) L_reverseFaceSelectedRows

def ReverseFaceSelectedRows.lookup {A : Type} (code : BitEncoding A) (fallback : A) :
    Program (List A × ℕ) A (prodBitEncoding (listBitEncoding code) N_reverseFaceSelectedRows) code :=
  (selectFramedListGetD code fallback).comp (swapProduct (listBitEncoding code) N_reverseFaceSelectedRows)

@[simp] theorem lookup_run {A : Type} (code : BitEncoding A) (fallback : A) (row : List A) (d : ℕ) :
    (lookup code fallback).run (row,d) = row[d]?.getD fallback := by simp [lookup]

/-- Decode the arrival and outgoing sign from the physical occurrence row. -/
def reverseFaceVisitAt (edges : List (ℕ × ℕ)) (signs : List Bool) (successors : List ℕ) (d : ℕ) :
    ReverseFaceVisitRow :=
  let edge := edges[d/2]?.getD (0,0)
  (d/2,(if d%2 = 1 then edge.2 else edge.1, signs[(successors[d]?.getD 0)/2]?.getD false))

def ReverseFaceSelectedRows.visitAtProgram : Program (((List (ℕ × ℕ) × List Bool) × List ℕ) × ℕ)
    ReverseFaceVisitRow (prodBitEncoding Context_reverseFaceSelectedRows N_reverseFaceSelectedRows) Visit := by
  let context := projectFirst Context_reverseFaceSelectedRows N_reverseFaceSelectedRows
  let dart := projectSecond Context_reverseFaceSelectedRows N_reverseFaceSelectedRows
  let sources := (projectFirst (prodBitEncoding Edges_reverseFaceSelectedRows Signs) L_reverseFaceSelectedRows).comp context
  let edges := (projectFirst Edges_reverseFaceSelectedRows Signs).comp sources
  let signs := (projectSecond Edges_reverseFaceSelectedRows Signs).comp sources
  let step := (lookup N_reverseFaceSelectedRows 0).comp (((projectSecond (prodBitEncoding Edges_reverseFaceSelectedRows Signs) L_reverseFaceSelectedRows).comp context).fanout dart)
  let edge := divTwo.comp dart
  let endpoints := (lookup Edge_reverseFaceSelectedRows (0,0)).comp (edges.fanout edge)
  let ends := ((projectSecond N_reverseFaceSelectedRows N_reverseFaceSelectedRows).comp endpoints).fanout ((projectFirst N_reverseFaceSelectedRows N_reverseFaceSelectedRows).comp endpoints)
  let arrival := (selectByBool N_reverseFaceSelectedRows).comp ((parity.comp dart).fanout ends)
  let signed := (lookup B_reverseFaceSelectedRows false).comp (signs.fanout (divTwo.comp step))
  exact edge.fanout (arrival.fanout signed)

@[simp] theorem ReverseFaceSelectedRows.visitAtProgram_run (edges : List (ℕ × ℕ)) (signs : List Bool)
    (successors : List ℕ) (d : ℕ) :
    visitAtProgram.run (((edges,signs),successors),d) = reverseFaceVisitAt edges signs successors d := by
  simp [visitAtProgram,reverseFaceVisitAt]

/-- The supplied unary vertex count and the actual old occurrence list
pay for the header. The numbered checkerboard supplies every
black contour and retains its canonical root. -/
def reverseFaceSelectedRowsProgram : Program (ℕ × ((List (ℕ × ℕ) × List Bool) × (List ℕ × List ℕ)))
    ReverseFaceEmitterInput (prodBitEncoding U_reverseFaceSelectedRows (prodBitEncoding (prodBitEncoding Edges_reverseFaceSelectedRows Signs) checkerboardMapBits))
    reverseFaceEmitterInputBits := by
  let S := prodBitEncoding Edges_reverseFaceSelectedRows Signs
  let pair := prodBitEncoding S checkerboardMapBits
  let n := projectFirst U_reverseFaceSelectedRows pair
  let data := projectSecond U_reverseFaceSelectedRows pair
  let old := (projectFirst S checkerboardMapBits).comp data
  let tables := (projectSecond S checkerboardMapBits).comp data
  let m := (framedListLengthUnary Edge_reverseFaceSelectedRows).comp ((projectFirst Edges_reverseFaceSelectedRows Signs).comp old)
  let context := old.fanout (faceSuccessorTableProgram.comp tables)
  let rows := (retainedWordRow (retainedWordRow visitAtProgram)).comp
    (context.fanout (numberedBlackContoursProgram.comp tables))
  exact (n.fanout m).fanout rows

/-- The exact contour order used by the emitter, with original directed
endpoint indices and the sign read from the next old edge. -/
theorem reverseFaceSelectedRowsProgram_atMap (n : ℕ) (edges : List (ℕ × ℕ)) (signs : List Bool)
    (map : MapCode) (well : map.WellFormed) :
    reverseFaceSelectedRowsProgram.run (n,((edges,signs),numericCheckerboardTables map)) =
      ((n,edges.length),(blackFaceRoots map well).map fun r =>
        (MapCode.orbitPortList (map.facePermutation well) r).map
          (reverseFaceVisitAt edges signs (numericSuccessorTable map.faceRotation) ∘ Fin.val)) := by
  simp only [reverseFaceSelectedRowsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,framedListLengthUnary_run,numberedBlackContoursProgram_exact map well,
    faceSuccessorTableProgram_mapCode,retainedWordRow_run,List.map_map,Function.comp_def,visitAtProgram_run]

abbrev Public_reverseFaceSelectedRows := SymPlGH.GHStatement.publicInputBits.toFinEncoding
abbrev publicCountsAndEndpoints :
    Program PlaneGraphInput (ℕ × List (ℕ × ℕ)) Public_reverseFaceSelectedRows (prodBitEncoding U_reverseFaceSelectedRows Edges_reverseFaceSelectedRows) :=
  SymPlGH.GHStatement.binaryMixedTracePublicGraphNumericProgram

@[simp] theorem publicCountsAndEndpoints_run (input : PlaneGraphInput) :
    publicCountsAndEndpoints.run input = (input.val.vertices,input.val.edges) := rfl

/-- Issue the ordinary counted face rows directly on an original public
graph and its signed occurrence list. -/
def reverseFacePublicRowsProgram : Program (PlaneGraphInput × List Bool) ReverseFaceEmitterInput
    (prodBitEncoding Public_reverseFaceSelectedRows Signs) reverseFaceEmitterInputBits := by
  let src := projectFirst Public_reverseFaceSelectedRows Signs
  let signed := projectSecond Public_reverseFaceSelectedRows Signs
  let raw := publicCountsAndEndpoints.comp src
  let n := (projectFirst U_reverseFaceSelectedRows Edges_reverseFaceSelectedRows).comp raw
  let edges := (projectSecond U_reverseFaceSelectedRows Edges_reverseFaceSelectedRows).comp raw
  let tables := publicNumberedFaceMapTablesProgram.comp src
  exact reverseFaceSelectedRowsProgram.comp (n.fanout ((edges.fanout signed).fanout tables))

/-- The public rows program returns the vertex and edge counts and, for each black face root, the
    visits along its face orbit. -/
@[simp] theorem reverseFacePublicRowsProgram_atMap (input : PlaneGraphInput) (signs : List Bool)
    (valid : input.val.Valid) (well : (input.val.computedMap valid).WellFormed) :
    let map := input.val.computedMap valid
    reverseFacePublicRowsProgram.run (input,signs) =
      ((input.val.vertices,input.val.edges.length),(blackFaceRoots map well).map fun r =>
        (MapCode.orbitPortList (map.facePermutation well) r).map
          (reverseFaceVisitAt input.val.edges signs (numericSuccessorTable map.faceRotation) ∘ Fin.val)) := by
  simp only [reverseFacePublicRowsProgram,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,publicCountsAndEndpoints_run,
    publicNumberedFaceMapTablesProgram_exact input valid,reverseFaceSelectedRowsProgram_atMap _ _ _ _ well]

end SymPlGH.ProjectingSpider
