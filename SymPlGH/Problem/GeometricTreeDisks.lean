module

public import SymPlGH.Problem.GeometricContourExpansion

/-!
# Actual disks of geometric tree contours

Read the host rows in their fan order and assemble the child disks
at their literal occurrences. The incoming dart survives at the
first port of each branch until its parent joins it.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.RootedOccurrenceTree
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData.CircleClipping
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : MultiGraph V E}
variable {d : PolygonalDrawing G} {D : d.TwoSidedStripData} {positive : Bool}
variable {rays : Dart E → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
variable (charts : ∀ v, HostFanChart F v)

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem child_isExternal {v : V} {children : List (E × RootedOccurrenceTree V E)}
    (valid : (node v children).Valid G) (c : E × RootedOccurrenceTree V E)
    (hc : c ∈ children) : G.src c.1 ∉ c.2.vertices := by
  rw [((compatible_node _ _).mp valid.1 c hc).1]
  exact root_notMem_child valid c hc

/-- Realize the root word of an actual geometric tree using the
same incidence recursion for each vertex coupon language. A
branch starts by moving the coupon cut to its incoming dart. -/
theorem rootedContour_of_geometricWords
    (contour : List V → List E → List (Dart E) → Prop)
    (reorder : ∀ {vs ws : List V} {es fs : List E} {word}, vs.Perm ws → es.Perm fs →
      contour vs es word → contour ws fs word)
    (graft : ∀ {leftVertices rightVertices : List V} {leftEdges rightEdges : List E}
      (front back child : List (Dart E)) (e : E) (side : Bool),
      leftVertices.Disjoint rightVertices → leftEdges.Disjoint rightEdges →
      (∀ f ∈ leftEdges, G.src f ∈ leftVertices ∧ G.dst f ∈ leftVertices) →
      (∀ f ∈ rightEdges, G.src f ∈ rightVertices ∧ G.dst f ∈ rightVertices) →
      (∀ a ∈ front, a.1 ≠ e) → (∀ a ∈ back, a.1 ≠ e) → (∀ a ∈ child, a.1 ≠ e) →
      contour leftVertices leftEdges (front ++ (e,side) :: back) →
      contour rightVertices rightEdges ((e,!side) :: child) →
      contour (leftVertices ++ rightVertices) (e :: leftEdges ++ rightEdges) (front ++ (child ++ back)))
    (rootAtom : ∀ v, contour [v] [] (charts v).dartRow)
    (branchAtom : ∀ v parent (target : G.dst parent = v), G.src parent ≠ v →
      contour [v] [] ((branchHostRow charts v parent target).map Subtype.val)) :
    (∀ (tree : RootedOccurrenceTree V E) (parent : E) (word : List (Dart E)),
      BranchWord charts tree parent word → tree.Valid G → G.src parent ∉ tree.vertices →
      (∀ a ∈ word, (G.dartPair a).1 ∈ tree.vertices ∧ a.1 ≠ parent) ∧
        contour tree.vertices tree.edges ((parent,false) :: word)) ∧
    (∀ (tree : RootedOccurrenceTree V E) (word : List (Dart E)),
      RootWord charts tree word → tree.Valid G → contour tree.vertices tree.edges word) := by
  have buildBranch : ∀ (tree : RootedOccurrenceTree V E) (parent : E) (word : List (Dart E)),
      BranchWord charts tree parent word → tree.Valid G → G.src parent ∉ tree.vertices →
      (∀ a ∈ word, (G.dartPair a).1 ∈ tree.vertices ∧ a.1 ≠ parent) ∧
        contour tree.vertices tree.edges ((parent,false) :: word) := by
    intro tree parent word shape
    induction shape with
    | node v children words parent target _ ih =>
      intro valid external
      let completeWords := completeChildWords children words
      have childFacts (c : E × RootedOccurrenceTree V E) (hc : c ∈ children) :=
        ih c hc (child_valid valid c hc) (child_isExternal valid c hc)
      have childDisks (c : E × RootedOccurrenceTree V E) (hc : c ∈ children) :
          contour c.2.vertices c.2.edges ((c.1,false) :: completeWords c) := by
        simpa only [completeWords,completeChildWords_mem children words c hc] using (childFacts c hc).2
      have childHosts (c : E × RootedOccurrenceTree V E) (hc : c ∈ children)
          (a : Dart E) (ha : a ∈ completeWords c) : (G.dartPair a).1 ∈ c.2.vertices ∧ a.1 ≠ c.1 :=
        (childFacts c hc).1 a ((completeChildWords_mem children words c hc) ▸ ha)
      let row := (branchHostRow charts v parent target).map Subtype.val
      have order : row.Perm (charts v).dartRow := (branchHostRow_perm charts v parent target).map _
      have complete (a : Dart E) : a ∈ row ↔ (G.dartPair a).1 = v :=
        order.mem_iff.trans ((charts v).mem_dartRow a)
      have source : G.src parent ≠ v :=
        fun eq => external (eq.symm ▸ (node v children).root_mem_vertices)
      have built := rootedContour_of_parts contour reorder graft
        v row (order.nodup_iff.mpr (charts v).dartRow_nodup) complete
        (branchAtom v parent target source) completeWords children valid childDisks childHosts
      refine ⟨?_,?_⟩
      · intro a ha
        rw [← branchResidualExpansion_eq charts v children valid words parent target source] at ha
        rcases mem_childContourExpansion children completeWords _ ha with raw | ⟨c,hc,inside⟩
        · obtain ⟨b,member,rfl⟩ := List.mem_map.mp raw
          exact ⟨b.property.symm ▸ (node v children).root_mem_vertices,
            branchTailDarts_away charts v parent target source b member⟩
        · have localHost := (childHosts c hc a inside).1
          refine ⟨child_vertex_mem_node c hc localHost,?_⟩
          intro same
          rcases dart_host_endpoints (G := G) a with source | sink
          · rw [same] at source
            exact external (child_vertex_mem_node c hc (source ▸ localHost))
          · rw [same,target] at sink
            exact root_notMem_child valid c hc (sink ▸ localHost)
      · rw [← branchContourExpansion_eq charts v children valid words parent target external]
        exact built
  refine ⟨buildBranch,?_⟩
  intro tree word shape valid
  cases shape with
  | node v children words branches =>
    let completeWords := completeChildWords children words
    have childFacts (c : E × RootedOccurrenceTree V E) (hc : c ∈ children) :=
      buildBranch c.2 c.1 (words c hc) (branches c hc)
        (child_valid valid c hc) (child_isExternal valid c hc)
    have childDisks (c : E × RootedOccurrenceTree V E) (hc : c ∈ children) :
        contour c.2.vertices c.2.edges ((c.1,false) :: completeWords c) := by
      simpa only [completeWords,completeChildWords_mem children words c hc] using (childFacts c hc).2
    have childHosts (c : E × RootedOccurrenceTree V E) (hc : c ∈ children)
        (a : Dart E) (ha : a ∈ completeWords c) : (G.dartPair a).1 ∈ c.2.vertices ∧ a.1 ≠ c.1 :=
      (childFacts c hc).1 a ((completeChildWords_mem children words c hc) ▸ ha)
    rw [← rootContourExpansion_eq charts v children valid words]
    exact rootedContour_of_parts contour reorder graft
      v (charts v).dartRow (charts v).dartRow_nodup (charts v).mem_dartRow (rootAtom v)
      completeWords children valid childDisks childHosts

variable {C K : Type} [Fintype C] [Field K] [DecidableEq C]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)}
  {table : Dart E → Matrix C C K}

private theorem graphTreeContour_geometricWords (identity : 1 ∈ tables) (labels : ∀ a, table a ∈ tables) :
    (∀ (tree : RootedOccurrenceTree V E) (parent : E) (word : List (Dart E)),
      BranchWord charts tree parent word → tree.Valid G → G.src parent ∉ tree.vertices →
      (∀ a ∈ word, (G.dartPair a).1 ∈ tree.vertices ∧ a.1 ≠ parent) ∧
        Nonempty (TreeContourDisk conjugate tables G table tree.vertices tree.edges ((parent,false) :: word))) ∧
    (∀ (tree : RootedOccurrenceTree V E) (word : List (Dart E)),
      RootWord charts tree word → tree.Valid G →
        Nonempty (TreeContourDisk conjugate tables G table tree.vertices tree.edges word)) := by
  refine rootedContour_of_geometricWords charts
    (fun vs es word => Nonempty (TreeContourDisk conjugate tables G table vs es word)) ?_ ?_ ?_ ?_
  · intro vs ws es fs word vertices edges source
    exact source.elim (fun D => ⟨D.ofPerm vertices edges⟩)
  · intro lv rv le re front back child e side distinct separate left right frontAway backAway childAway L R
    obtain ⟨L⟩ := L
    obtain ⟨R⟩ := R
    exact TreeContourDisk.exists_joinChild front back child e side distinct separate left right frontAway backAway childAway L R
  · intro v
    exact TreeContourDisk.exists_singleVertex identity labels v (charts v).dartRow
      (charts v).dartRow_nodup (charts v).mem_dartRow
  · intro v parent target _
    let row := (branchHostRow charts v parent target).map Subtype.val
    have order : row.Perm (charts v).dartRow := (branchHostRow_perm charts v parent target).map _
    exact TreeContourDisk.exists_singleVertex identity labels v row
      (order.nodup_iff.mpr (charts v).dartRow_nodup)
      (fun a => order.mem_iff.trans ((charts v).mem_dartRow a))

/-- The root of a connected tree has its geometric residual word
with no additional incoming port. -/
theorem treeContourDisk_of_rootWord (identity : 1 ∈ tables)
    (labels : ∀ a, table a ∈ tables)
    {tree : RootedOccurrenceTree V E} {word : List (Dart E)}
    (shape : RootWord charts tree word) (valid : tree.Valid G) :
    Nonempty (TreeContourDisk conjugate tables G table tree.vertices tree.edges word) := by
  exact (graphTreeContour_geometricWords charts identity labels).2 tree word shape valid

end SymPlGH
