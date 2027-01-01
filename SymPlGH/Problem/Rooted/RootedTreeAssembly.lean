module

public import SymPlGH.Problem.TreeContourValue
public import SymPlGH.Problem.ChildContourExpansion

/-!
# Assembling the children of an occurrence tree

The parent star starts with its complete cyclic row. A child
disk supplies the replacement word at exactly its tree dart.
Disjoint child vertex sets keep the independent sums separate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.RootedOccurrenceTree
open scoped Classical

variable {V E : Type} [DecidableEq E] {G : MultiGraph V E}

/-- Traverse the children of a vertex in their literal occurrence slots.
The initial disc, single-wire attachment and order-invariance of the
internal sums are independent of the vertex coupon language. -/
theorem rootedContour_of_parts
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
    (v : V) (row : List (Dart E)) (nodup : row.Nodup)
    (complete : ∀ a, a ∈ row ↔ (G.dartPair a).1 = v)
    (initial : contour [v] [] row)
    (words : E × RootedOccurrenceTree V E → List (Dart E)) :
    ∀ children : List (E × RootedOccurrenceTree V E), (node v children).Valid G →
      (∀ c ∈ children, contour c.2.vertices c.2.edges ((c.1,false) :: words c)) →
      (∀ c ∈ children, ∀ a ∈ words c, (G.dartPair a).1 ∈ c.2.vertices ∧ a.1 ≠ c.1) →
      contour (node v children).vertices (node v children).edges (childContourExpansion children words row) := by
  intro children
  induction children with
  | nil =>
    intro valid _ _
    simpa only [vertices_node,edges_node,List.flatMap_nil,childContourExpansion_nil] using initial
  | cons head tail ih =>
    intro valid childrenDisk hosted
    let parentTree := node v tail
    have root_facts := (compatible_node _ _).mp valid.1 head (List.mem_cons_self ..)
    have all_vertices : (v :: (head.2.vertices ++ tail.flatMap (fun c => c.2.vertices))).Nodup := by
      simpa only [vertices_node,List.flatMap_cons] using valid.2
    have outsideRoot := (List.nodup_cons.mp all_vertices).1
    have chunks := List.nodup_append.mp (List.nodup_cons.mp all_vertices).2
    have tailValid : parentTree.Valid G := by
      refine ⟨(compatible_node _ _).mpr (fun c hc =>
        (compatible_node _ _).mp valid.1 c (List.mem_cons_of_mem _ hc)),?_⟩
      rw [vertices_node,List.nodup_cons]
      exact ⟨fun h => outsideRoot (List.mem_append_right _ h),chunks.2.1⟩
    have parent := ih tailValid (fun c hc => childrenDisk c (List.mem_cons_of_mem _ hc))
      (fun c hc => hosted c (List.mem_cons_of_mem _ hc))
    have branch := childrenDisk head (List.mem_cons_self ..)
    have vertexDisjoint : parentTree.vertices.Disjoint head.2.vertices := by
      intro x left right
      rw [vertices_node,List.mem_cons] at left
      rcases left with rfl | left
      · exact outsideRoot (List.mem_append_left _ right)
      · exact chunks.2.2 x right x left rfl
    have leftEndpoints := edge_endpoints_mem parentTree tailValid.1
    have rightEndpoints := edge_endpoints_mem head.2 root_facts.2.2
    have edgeDisjoint : parentTree.edges.Disjoint head.2.edges := by
      intro e hp hq
      exact vertexDisjoint (leftEndpoints e hp).1 (rightEndpoints e hq).1
    have rootDart : (head.1,true) ∈ row :=
      (complete _).mpr (by simpa only [dartPair,ite_true,Prod.fst] using root_facts.1)
    obtain ⟨front,back,rowEq⟩ := List.append_of_mem rootDart
    have ends : (front ++ (head.1,true) :: back).Nodup := rowEq ▸ nodup
    have otherRow (a : Dart E) (member : a ∈ front ++ back) : a.1 ≠ head.1 := by
      rcases a with ⟨f,flag⟩
      intro key
      change f = head.1 at key
      subst f
      cases flag
      · have atRoot : (head.1,false) ∈ row := by
          rw [rowEq]
          exact (List.mem_append.mp member).elim (List.mem_append_left _)
            (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
        have target : G.dst head.1 = v := (complete _).mp atRoot
        exact child_nonloop valid head (List.mem_cons_self ..) (root_facts.1.trans target.symm)
      · have split := List.nodup_append.mp ends
        rcases List.mem_append.mp member with left | right
        · exact split.2.2 _ left _ (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp split.2.1).1 right
    have otherExpanded (rs : List (Dart E)) (inside : ∀ a ∈ rs, a ∈ front ++ back) :
        ∀ a ∈ childContourExpansion tail words rs, a.1 ≠ head.1 := by
      intro a ha
      rcases mem_childContourExpansion tail words rs ha with h | ⟨c,hc,hword⟩
      · exact otherRow a (inside a h)
      have hh := (hosted c (List.mem_cons_of_mem _ hc) a hword).1
      rcases a with ⟨f,flag⟩
      intro key
      change f = head.1 at key
      subst f
      cases flag
      · have owner : G.dst head.1 ∈ parentTree.vertices := by
          simp only [parentTree,vertices_node]
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,hc,hh⟩)
        exact vertexDisjoint owner (root_facts.2.1.symm ▸ head.2.root_mem_vertices)
      · have owner : G.src head.1 ∈ c.2.vertices := hh
        exact root_notMem_child tailValid c hc (root_facts.1 ▸ owner)
    have headKeyAbsent : ∀ c ∈ tail, ((head.1,true) : Dart E).1 ≠ c.1 := by
      have hkeys := child_edges_nodup valid
      have erased := (List.nodup_cons.mp (show (head.1 :: tail.map Prod.fst).Nodup from hkeys)).1
      intro c hc same
      exact erased (List.mem_map.mpr ⟨c,hc,same.symm⟩)
    let first := childContourExpansion tail words front
    let last := childContourExpansion tail words back
    have former : childContourExpansion tail words row = first ++ (head.1,true) :: last := by
      rw [rowEq]
      simp only [first,last,childContourExpansion,List.flatMap_append,List.flatMap_cons,
        childContourBlock_absent tail words (head.1,true) headKeyAbsent,List.singleton_append]
    have firstMatch : childContourExpansion (head::tail) words front = first :=
      childContourExpansion_cons_other head tail words front
        (fun a ha => otherRow a (List.mem_append_left _ ha))
    have lastMatch : childContourExpansion (head::tail) words back = last :=
      childContourExpansion_cons_other head tail words back
        (fun a ha => otherRow a (List.mem_append_right _ ha))
    have newer : childContourExpansion (head::tail) words row = first ++ (words head ++ last) := by
      rw [rowEq]
      unfold childContourExpansion at firstMatch lastMatch ⊢
      rw [List.flatMap_append,List.flatMap_cons,firstMatch,lastMatch,
        childContourBlock_cons_same head tail words (head.1,true) rfl]
    have orientedBranch :
        contour head.2.vertices head.2.edges
          ((head.1,!true) :: words head) := branch
    have forward := graft first last (words head) head.1 true
      vertexDisjoint edgeDisjoint leftEndpoints rightEndpoints
      (otherExpanded front (fun _ => List.mem_append_left _))
      (otherExpanded back (fun _ => List.mem_append_right _))
      (fun a ha => (hosted head (List.mem_cons_self ..) a ha).2)
      (former ▸ parent) orientedBranch
    have order : (parentTree.vertices ++ head.2.vertices).Perm (node v (head::tail)).vertices := by
      simp only [parentTree,vertices_node,List.cons_append,List.flatMap_cons]
      exact List.Perm.cons _ List.perm_append_comm
    have wires : (head.1 :: parentTree.edges ++ head.2.edges).Perm (node v (head::tail)).edges := by
      simp only [parentTree,edges_node,List.flatMap_cons,List.cons_append]
      exact List.Perm.cons _ List.perm_append_comm
    exact newer.symm ▸ reorder order wires forward


variable {C K : Type} [Fintype E] [Fintype C] [Field K] [DecidableEq C]
  {conjugate : K →+* K} {tables : Set (Matrix C C K)}
  {table : Dart E → Matrix C C K}

/-- A literal parent row with all child disks available gives the
disk of the tree. The arity and order are the expanded row, with
each child slot replaced by its residual word. -/
theorem TreeContourDisk.exists_node (identity : 1 ∈ tables)
    (labels : ∀ a, table a ∈ tables) (v : V) (row : List (Dart E)) (nodup : row.Nodup)
    (complete : ∀ a, a ∈ row ↔ (G.dartPair a).1 = v)
    (words : E × RootedOccurrenceTree V E → List (Dart E)) :
    ∀ children : List (E × RootedOccurrenceTree V E), (node v children).Valid G →
      (∀ c ∈ children, Nonempty
        (TreeContourDisk conjugate tables G table c.2.vertices c.2.edges
          ((c.1,false) :: words c))) →
      (∀ c ∈ children, ∀ a ∈ words c, (G.dartPair a).1 ∈ c.2.vertices ∧ a.1 ≠ c.1) →
      Nonempty (TreeContourDisk conjugate tables G table (node v children).vertices
        (node v children).edges (childContourExpansion children words row)) := by
  refine rootedContour_of_parts (G := G) (fun vs es word => Nonempty (TreeContourDisk conjugate tables G table vs es word))
    ?_ ?_ v row nodup complete ?_ words
  · intro vs ws es fs word vertices edges source
    exact source.elim (fun D => ⟨D.ofPerm vertices edges⟩)
  · intro lv rv le re front back child e side distinct separate left right frontAway backAway childAway L R
    obtain ⟨L⟩ := L
    obtain ⟨R⟩ := R
    exact exists_joinChild front back child e side distinct separate left right frontAway backAway childAway L R
  · exact exists_singleVertex identity labels v row nodup complete

end SymPlGH
