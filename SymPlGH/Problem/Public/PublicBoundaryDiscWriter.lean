module

public import SymPlGH.Problem.Public.PublicComputedMap
public import SymPlGH.Problem.Bipartite.BipartiteColoring
public import SymPlGH.Problem.ComputedRotationTableProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomEdgeProgram
public import SymPlGH.Problem.Selected.SelectedFaceTree
public import SymPlGH.Complexity.Structured.FramedListEnumerate

/-!
# Boundary stencil data from a public plane graph

The boundary tour uses the computed rotation and edge pairing of the
public graph. Each dart carries its ordered endpoint addresses and the
two inherited shore bits at those addresses.
-/

@[expose] public section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian SymPlGH.Source
open PlanarCounting.Statement

noncomputable section

/-- A boundary disc request: a public plane graph input with a vertex and its flags. -/
abbrev PublicBoundaryDiscRequest := PlaneGraphInput × (ℕ × List Bool)

/-- The bit encoding of `PublicBoundaryDiscRequest`. -/
abbrev publicBoundaryDiscRequestBits : BitEncoding PublicBoundaryDiscRequest :=
  prodBitEncoding SymPlGH.GHStatement.publicInputBits.toFinEncoding
    (prodBitEncoding natBitEncoding (listBitEncoding boolBitEncoding))

/-- The bit encoding of pairs of `boolBitEncoding` and `boolBitEncoding`. -/
abbrev publicBoundaryDiscTagBits := prodBitEncoding boolBitEncoding boolBitEncoding

/-- The selected face uses the rotation of the original public multigraph. -/
def publicBoundaryDiscMap (input : PlaneGraphInput) : MapCode :=
  input.val.computedMap (Classical.choose input.property)

/-- The two addresses are the host of the current dart and the host of its
paired dart, in that order. The shore bits use the same order. -/
def publicDiscDartStencil (edges : List (ℕ × ℕ)) (shores : List Bool) (dart : ℕ) :
    AddressedFaceStencil (Bool × Bool) :=
  let edge := edges[dart / 2]?.getD (0, 0)
  let current := if dart % 2 = 1 then edge.1 else edge.2
  let paired := if dart % 2 = 1 then edge.2 else edge.1
  ((shores[current]?.getD false, shores[paired]?.getD false), [current, paired])

abbrev N_publicBoundaryDiscWriter := natBitEncoding
abbrev B_publicBoundaryDiscWriter := boolBitEncoding
abbrev PublicBoundaryDiscWriter.Endpoints := prodBitEncoding N_publicBoundaryDiscWriter N_publicBoundaryDiscWriter
open PublicBoundaryDiscWriter
abbrev PublicBoundaryDiscWriter.Edges := listBitEncoding Endpoints
abbrev PublicBoundaryDiscWriter.Shores := listBitEncoding B_publicBoundaryDiscWriter

open PlanarHom.Complexity in
def mixedEndpointsProgram :
    Program MixedCode (List (ℕ × ℕ)) MixedCode.encoding.toFinEncoding Edges := by
  let source := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
  let target := BitEncoding.ofLocal Endpoints
  let pairProgram := SymPlGH.Problem.GraphMatrix.firstEndpointProgram.fanout
    SymPlGH.Problem.GraphMatrix.secondEndpointProgram
  have hpair : FP source target pairProgram.run := FP.ofLocalProgram pairProgram
  have h := MixedCode.fp_edges.comp
    ((PlanarHom.ListMapMachines.fp_map source target _ hpair).comp
      (PlanarHom.LocalListRecode.fp_recode target))
  exact h.toLocalProgram Edges (fun _ => rfl)

@[simp] theorem mixedEndpointsProgram_run (g : PlanarHom.Complexity.MixedCode) :
    mixedEndpointsProgram.run g = g.edges.map (fun e => (e.1, e.2.1)) := by
  rfl

abbrev DartInput := prodBitEncoding (prodBitEncoding Edges Shores) N_publicBoundaryDiscWriter

def publicDiscDartStencilProgram :
    Program ((List (ℕ × ℕ) × List Bool) × ℕ) (AddressedFaceStencil (Bool × Bool))
      DartInput (addressedFaceStencilBits publicBoundaryDiscTagBits) := by
  let retained := projectFirst (prodBitEncoding Edges Shores) N_publicBoundaryDiscWriter
  let dart := projectSecond (prodBitEncoding Edges Shores) N_publicBoundaryDiscWriter
  let edges := (projectFirst Edges Shores).comp retained
  let shores := (projectSecond Edges Shores).comp retained
  let edge := (selectFramedListGetD Endpoints (0, 0)).comp ((divTwo.comp dart).fanout edges)
  let first := (projectFirst N_publicBoundaryDiscWriter N_publicBoundaryDiscWriter).comp edge
  let second := (projectSecond N_publicBoundaryDiscWriter N_publicBoundaryDiscWriter).comp edge
  let odd := parity.comp dart
  let current := (selectByBool N_publicBoundaryDiscWriter).comp (odd.fanout (first.fanout second))
  let paired := (selectByBool N_publicBoundaryDiscWriter).comp (odd.fanout (second.fanout first))
  let fromShore := (selectFramedListGetD B_publicBoundaryDiscWriter false).comp (current.fanout shores)
  let toShore := (selectFramedListGetD B_publicBoundaryDiscWriter false).comp (paired.fanout shores)
  exact (fromShore.fanout toShore).fanout (listFixedPrograms DartInput N_publicBoundaryDiscWriter [current, paired])

private theorem selectByBool_pair (condition : Bool) (choices : ℕ × ℕ) :
    (selectByBool N_publicBoundaryDiscWriter).run (condition, choices) =
      if condition then choices.1 else choices.2 := by
  cases choices
  rfl

@[simp] theorem publicDiscDartStencilProgram_run
    (edges : List (ℕ × ℕ)) (shores : List Bool) (dart : ℕ) :
    publicDiscDartStencilProgram.run ((edges, shores), dart) =
      publicDiscDartStencil edges shores dart := by
  by_cases h : dart % 2 = 1 <;> simp [publicDiscDartStencilProgram, publicDiscDartStencil, selectByBool_pair, h]

def publicBoundaryDiscMixedProgram :
    Program PublicBoundaryDiscRequest PlanarHom.Complexity.MixedCode publicBoundaryDiscRequestBits
      PlanarHom.Complexity.MixedCode.encoding.toFinEncoding :=
  (SymPlGH.GHStatement.publicMixedCode_fp.toLocalProgram _ (fun _ => rfl)).comp
    (projectFirst SymPlGH.GHStatement.publicInputBits.toFinEncoding (prodBitEncoding N_publicBoundaryDiscWriter Shores))

@[simp] theorem publicBoundaryDiscMixedProgram_run (request : PublicBoundaryDiscRequest) :
    publicBoundaryDiscMixedProgram.run request = request.1.val.toPlanarHomMixedCode := by
  rfl

def dartIndicesProgram :
    Program (List ℕ) (List ℕ) (listBitEncoding N_publicBoundaryDiscWriter) (listBitEncoding N_publicBoundaryDiscWriter) :=
  (mapFramedList (projectFirst N_publicBoundaryDiscWriter N_publicBoundaryDiscWriter)).comp (enumerateFramedList N_publicBoundaryDiscWriter)

@[simp] theorem dartIndicesProgram_run (row : List ℕ) :
    dartIndicesProgram.run row = List.range row.length := by
  simp [dartIndicesProgram, List.mapIdx_eq_ofFn, List.ofFn_eq_map, Function.comp_def,
    List.map_coe_finRange_eq_range]

end

end SymPlGH.Record
