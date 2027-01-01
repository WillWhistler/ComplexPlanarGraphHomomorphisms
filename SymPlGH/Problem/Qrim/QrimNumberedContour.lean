module

public import SymPlGH.Problem.Qrim.QrimMeasuredForest
public import SymPlGH.Problem.GeneratedMeasuredForest
public import SymPlGH.Problem.Numbered.NumberedBodyTreeRecovery
public import SymPlGH.Problem.Numbered.NumberedBodyRootRead
public import PlanarHom.SourceListRecode

/-!
# A costed original Q-rim contour

The old numbered tree scan selects original return occurrences.
Their exact indices and the original rotation rows seed the checked
measured graft writer. Its final row keeps the cross contacts and the
non-tree return contacts in one literal ordered contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open PlanarHom.Complexity (FP)
open PlanarHom.Complexity.PairProjectionMachines
open scoped Classical

/-- The input of the Q-rim contour: the marked body edges with the root, and the rotation rows. -/
abbrev QrimContourInput := (List BodyEdgeMark × ℕ) × (List (List ℕ) × List ℕ)

abbrev N_qrimNumberedContour := natBitEncoding
abbrev B_qrimNumberedContour := boolBitEncoding
abbrev QrimNumberedContour.PN := PlanarHom.Complexity.BitEncoding.nat
open QrimNumberedContour
abbrev QrimNumberedContour.Tree := prodBitEncoding (listBitEncoding bodyEdgeMarkBits) N_qrimNumberedContour
abbrev Word_qrimNumberedContour := PN.list.toFinEncoding
abbrev QrimNumberedContour.Original := PN.list.list.prod PN.list
abbrev LocalTree := PlanarHom.Complexity.BitEncoding.ofLocal Tree
abbrev Input_qrimNumberedContour := LocalTree.prod Original
abbrev Output_qrimNumberedContour := PN.list.prod (PN.prod (PN.prod PN.list)).list

/-- The bit encoding of `QrimContourInput`. -/
abbrev qrimContourInputBits : BitEncoding QrimContourInput := Input_qrimNumberedContour.toFinEncoding

def selectedQrimEdgesProgram : Program (List BodyEdgeMark × ℕ) (List ℕ) Tree Word_qrimNumberedContour :=
  let edge := (projectFirst N_qrimNumberedContour B_qrimNumberedContour).comp (projectSecond N_qrimNumberedContour (prodBitEncoding N_qrimNumberedContour B_qrimNumberedContour))
  (PlanarHom.SourceListRecode.program PN).comp ((mapFramedList edge).comp numberedBodyTreeProgram)

/-- The contour writer consumes the tree indices printed by the
actual marked-edge scan. The rotation table and initial row are retained
literally from the original drawing's numbered cycles. -/
def numberedQrimContourProgram : Program QrimContourInput (List ℕ × List BodyEdit) qrimContourInputBits
    Output_qrimNumberedContour.toFinEncoding := by
  let oldTree := (FP.ofLocalProgram selectedQrimEdgesProgram).transportOutput (ec := PN.list) (fun _ => rfl)
  let tree := (fp_fst LocalTree Original).comp oldTree
  let original := fp_snd LocalTree Original
  let rotations := original.comp (fp_fst PN.list.list PN.list)
  let seed := original.comp (fp_snd PN.list.list PN.list)
  let inputs := (tree.pair rotations).pair seed
  exact (inputs.comp fp_numberedBodyForestRoster).toLocalProgram Output_qrimNumberedContour.toFinEncoding (fun _ => rfl)

/-- The contour program builds the body forest roster from the numbered tree scan. -/
@[simp] theorem numberedQrimContourProgram_run (input : QrimContourInput) :
    numberedQrimContourProgram.run input =
      numberedBodyForestRoster (((numberedBodyTreeProgram.run input.1).map (fun x => x.2.1), input.2.1),
          input.2.2) := by
  rfl

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Kasteleyn PlanarityLRRealization SymPlGH.Source Set PlaneOrientation

variable {V E : Type} [Finite V] [Finite E] [DecidableEq E] {G : MultiGraph V E}

omit [Finite V] in
private theorem exists_qrimRootRow_atOriginal {D : PlaneDrawing G} (atlas : ExactRibbonAtlas D)
    (number : E ↪ ℕ) (original : RotationRows G) (root : V)
    (orientation : original.row root ~r List.ofFn (fun i => ((atlas.row root).label i).val)) :
    ∃ row : NumberedRimCapMeasure (atlas.vertex root).rayAligned.chart (outgoingRibbonCap atlas.strip root),
      (List.ofFn (fun i => (row.label i).val)).map (bodyPortNumber number) =
        (original.row root).map (bodyPortNumber number) := by
  cases shape : original.row root with
  | nil =>
    have empty : List.ofFn (fun i => ((atlas.row root).label i).val) = [] := by
      obtain ⟨steps,rotates⟩ := orientation
      simpa [shape] using rotates.symm
    exact ⟨atlas.row root,by rw [empty]⟩
  | cons first rest =>
    have place : (G.dartPair first).1 = root := (original.mem root first).mp (shape.symm ▸ List.mem_cons_self ..)
    obtain ⟨row,_,printed⟩ := exists_recut_numberedBodyRoot
      (plate := fun v => (atlas.vertex v).rayAligned) (strip := atlas.strip)
      number original root (atlas.row root) ⟨first,place⟩ orientation
    have restores : recutBodyRow (bodyPortNumber number first, (first :: rest).map (bodyPortNumber number)) =
        (first :: rest).map (bodyPortNumber number) := by simp [recutBodyRow]
    refine ⟨row,?_⟩
    rw [List.map_ofFn]
    exact printed.trans (shape ▸ restores)

set_option backward.isDefEq.respectTransparency false in
/-- Keep the original root gap on the exact numbered forest contour.
It is disjoint from every original full cap, so the paired ends of
each exposed cap can be read in the same based rim. -/
theorem exists_numberedQrimContour_withClearBase [DecidableEq V] {D : PlaneDrawing G} (atlas : ExactRibbonAtlas D)
    (returns : Finset E) (c : G.Components returns) (root : V)
    (rootAt : Quotient.mk (G.componentSetoid returns) root = c)
    (site : V ↪ ℕ) (number : E ↪ ℕ) (vertices : List V) (unique : vertices.Nodup) (sites : ∀ v, v ∈ vertices)
    (edges : List E) (allEdges : ∀ e, e ∈ edges) (edgeIDs : ∀ i : Fin edges.length, number (edges.get i) = i.val)
    (original : RotationRows G)
    (orientation : ∀ v, original.row v ~r List.ofFn (fun i => ((atlas.row v).label i).val)) :
    let input := (((qrimReturnComponent returns c).numberedBodyTreeIncidence site edges,site root),
      numberedBodyRotations number original vertices,(original.row root).map (bodyPortNumber number))
    ∃ row : QrimComponentContour atlas returns c,
      (numberedQrimContourProgram.run input).1 = row.word.map (bodyPortNumber number)
      ∧ (∃ base, ∃ W : BasedRimWord (originalDartCutPoint (fun v => (atlas.vertex v).rayAligned)) D.support
          (frontier (homeomorphicClosedDisk row.chart)) base row.word,
        W.HasWinding 1 ∧ ∀ d : Dart E, base ∉ Set.range ((atlas.strip d.1).capArc d.2)) := by
  intro input
  let body := qrimReturnComponent returns c
  have live : root ∈ body.vertices := rootAt
  obtain ⟨tree,darts,vertexRead,kept,atRoot,forest,spans,distinct,used,printed⟩ :=
    body.exists_numberedBodyRootedTree site edges root live (fun e _ => allEdges e)
  let selected := darts.map (fun d => edges.get d.1)
  have printedEdges : ((numberedBodyTreeProgram.run (body.numberedBodyTreeIncidence site edges,site root)).map
      (fun x => x.2.1)) = selected.map number := by
    rw [printed]
    simp only [selected,List.map_map]
    exact List.map_congr_left (fun d _ => (edgeIDs d.1).symm)
  obtain ⟨initial,initialPrint⟩ := exists_qrimRootRow_atOriginal atlas number original root (orientation root)
  let disk := fun v => (atlas.vertex v).rayAligned
  have separate : Pairwise (fun v w => Disjoint (disk v).disk (disk w).disk) := by
    simpa only [disk, ExactDrawingVertexDisk.rayAligned_disk] using atlas.disks
  obtain ⟨chart,word,W,shape,names,_,winding,_,literal,_⟩ :=
    exists_generatedMeasuredForestContour_with disk atlas.strip separate atlas.strips atlas.exactCore tree root atRoot
      forest spans number original vertices unique (fun v _ => sites v) selected distinct (fun e => (used e).symm)
      atlas.row (fun v _ => orientation v) (fun v _ => (atlas.vertexPositive v).trans (atlas.vertexPositive root).symm)
      initial (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
  rw [atlas.vertexPositive] at winding
  have sameVertices (v : V) : v ∈ tree.vertices ↔ Quotient.mk (G.componentSetoid returns) v = c := by
    rw [vertexRead]
    refine ⟨fun reaches => ?_, fun belongs => qrimReturnComponent_reaches returns c live belongs⟩
    have path := (body.reachable_iff_namedEdgeConnected live).mp reaches
    have old : G.componentSetoid returns root v :=
      namedEdgeConnected_mono _ _ (fun _ h => by exact h.1) _ _ path
    exact (Quotient.sound old).symm.trans rootAt
  refine ⟨⟨tree, chart, word, sameVertices, fun e present => (kept present).1, forest, shape, names, _, W, winding⟩, ?_,
      _, W, winding,
    fun d => basedRootRim_off_all_caps disk atlas.strip separate initial d⟩
  rw [numberedQrimContourProgram_run]
  change (numberedBodyForestRoster (((numberedBodyTreeProgram.run
      (body.numberedBodyTreeIncidence site edges, site root)).map
    (fun x => x.2.1), numberedBodyRotations number original vertices), (original.row root).map
        (bodyPortNumber number))).1 = _
  rw [printedEdges, ← initialPrint]
  exact literal

end SymPlGH.TwoSorted
