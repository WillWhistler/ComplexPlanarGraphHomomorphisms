module

public import SymPlGH.Problem.GeometricTreeDisks
public import SymPlGH.Problem.TreeContourReorientation
public import SymPlGH.Problem.ClosedGraphContourAssembly
public import SymPlGH.Problem.DartWordNoncrossing
public import PlanarHom.PlanarityLRPlanarContourNecessity
public import PlanarHom.PlanarityLRDirectedRootMembership
public import PlanarHom.PlanarityLRComponentTreeCardinality

/-!
# The actual boundary of a connected DFS tree

One geometric row system gives both the disk's order and the
nonalternation of paired residual occurrences. The original input's
arm tables are transported along the DFS reorientation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.Complexity PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.RootedOccurrenceTree
open PlanarHom.PlanarityLRDirect PlanarHom.PlanarityLRRealization
open PlanarHom.PlanarityDepthFirstSearch PlanarHom.PlanarityLRRawConstraints
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
open scoped Classical

variable {C K : Type} [Fintype C] [DecidableEq C] [Field K]

/-- Every connected plane input admits an actual complete tree
contour with its original interaction on each occurrence. -/
theorem connected_tree_contour_existence (conjugate : K →+* K) (tables : Set (Matrix C C K))
    (identity : 1 ∈ tables) : ConnectedTreeContourExistence conjugate tables := by
  intro g b valid plane connected W labels
  have planar : g.PlanarValid b 0 := (g.planarValid_iff valid).mpr plane
  obtain ⟨r, ⟨heightZero, root⟩, _⟩ := exists_unique_dfsRoot_of_support_connected g valid connected
  obtain ⟨_,_,_,_,F,_,charts,route⟩ := exists_computedRootCircleRoutings g planar false
  obtain ⟨R⟩ := route r
  let rows := dfsGeometricRows g valid F charts
  let tree := dfsTree g valid r
  let ports := directedRootPorts g valid rows r
  let reorient := (dfsDartEquiv g).symm
  let table := edgeEndTable W ∘ reorient
  have allowed : ∀ a, table a ∈ tables :=
    fun a => edgeEndTable_mem tables identity W labels (reorient a)
  have treeValid := dfsTree_valid g valid r
  obtain ⟨D⟩ := treeContourDisk_of_rootWord charts (conjugate := conjugate) identity allowed
    (computedRootWord g valid F charts r heightZero) treeValid
  have vertexFull : ∀ v, v ∈ tree.vertices := fun v =>
    (dfsTree_root_vertices g valid r v heightZero).mpr (root v)
  have treeMem (e : Fin g.edges.length) :
      e ∈ tree.edges ↔ isTree g e.val = true := by
    rw [dfsTree_root_edges g valid r heightZero]
    exact and_iff_left (root (dfsSource g valid e))
  have portMem (a : Dart (Fin g.edges.length)) : a ∈ ports ↔ a.1 ∉ tree.edges := by
    rw [treeMem]
    constructor
    · intro h
      simp [mem_directedRootPorts_nonTree g valid rows r a h]
    · intro h
      exact mem_directedRootPorts_of_component g valid rows r heightZero a
        (Bool.eq_false_iff.mpr h) (root ((dfsGraph g valid).dartPair a).1)
  have geometricWord := computedComponentRootWord_eq g valid F charts r R.word
  have atRoot : (⟨componentRoot g r.val,(componentRoot_spec g r.isLt).1⟩ : Fin g.vertices) = r :=
    Fin.ext (root r)
  rw [atRoot] at geometricWord
  have pullHost (a : Dart (Fin g.edges.length)) :
      ((g.toMultiGraph valid).dartPair (reorient a)).1 = ((dfsGraph g valid).dartPair a).1 := by
    simpa only [reorient,Equiv.apply_symm_apply] using (dfsDartEquiv_host g valid (reorient a)).symm
  have noAlternation (a b : Dart (Fin g.edges.length)) (distinct : a.1 ≠ b.1) :
      ¬ [a,b,(a.1,!a.2),(b.1,!b.2)].Sublist ports := by
    change R.outputs.map PortArrival.label = ports at geometricWord
    rw [← geometricWord]
    exact R.no_alternating_label_sublist a b distinct
  obtain ⟨residual,project,nodup,full,noncrossing⟩ :=
    exists_noncrossingResidualWord_of_dartEquiv (fun e => e ∉ tree.edges) ports
      (directedRootPorts_nodup g valid rows r) portMem noAlternation reorient (fun _ => rfl)
  refine ⟨⟨tree.vertices,treeValid.2,vertexFull,tree.edges,valid_edges_nodup tree treeValid,
    residual,nodup,full,noncrossing,?_⟩⟩
  change TreeContourDisk conjugate tables (g.toMultiGraph valid) (edgeEndTable W)
    tree.vertices tree.edges (residual.map fun a => (a.1.val,a.2))
  rw [project]
  exact D.pullDarts reorient (fun _ => rfl) pullHost

end SymPlGH
