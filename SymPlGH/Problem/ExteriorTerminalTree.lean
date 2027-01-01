module

public import SymPlGH.Problem.ConnectedExteriorSegments
public import SymPlGH.Problem.ExteriorFirstContact
public import SymPlGH.Problem.ExteriorSpanningTree
public import SymPlGH.Problem.JordanModelCoordinates

/-!
# An exterior tree with named first-contact vertices

The straight pieces lie in the common open exterior. Each
original access arc is cut at the first hit of their union, and
that hit is a literal vertex of the selected spanning tree.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

abbrev ExteriorTerminalTree.model := euclideanCoordinates.toHomeomorph
open ExteriorTerminalTree

private theorem exists_nearby_point {U : Set Plane} (openU : IsOpen U) {root : Plane}
    (inside : root ∈ U) : ∃ p ∈ U, p ≠ root := by
  obtain ⟨ε,positive,around⟩ := Metric.isOpen_iff.mp openU root inside
  let p : Plane := (root.1 + ε / 2,root.2)
  have inBall : p ∈ Metric.ball root ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,dist_self]
    simp only [p,add_sub_cancel_left,max_lt_iff]
    rw [abs_of_pos (by positivity)]
    exact ⟨by linarith,positive⟩
  refine ⟨p,around inBall,fun same => ?_⟩
  have x := congrArg Prod.fst same
  change root.1 + ε / 2 = root.1 at x
  linarith

variable {J : Type} [Finite J]

/-- The tree lies entirely in one exterior corridor. Each clipped
access arc has its original start, its own new tree vertex, and no
other contact with the tree. The component index of each arc is
unchanged. -/
theorem exists_exteriorTerminalTree {U : Set Plane}
    (openU : IsOpen U) (connected : IsPathConnected U) (arc : J → C(I,Plane))
    (start : ∀ j, arc j 0 ∉ U) (tip : ∀ j, arc j 1 ∈ U)
    (injective : ∀ j, Function.Injective (arc j)) :
    ∃ (T : Graph Schoenflies.Plane Schoenflies.Piece) (root : Plane) (cut : J → I),
      T.Finite ∧ T.IsTree ∧ T.IsDrawing Schoenflies.segmentDrawing ∧
      (model.symm '' T.pointSet Schoenflies.segmentDrawing ⊆ U) ∧ model root ∈ T.vertexSet ∧
      ∀ j, 0 < cut j ∧ model (arc j (cut j)) ∈ T.vertexSet ∧
        (Set.range (initialBoundaryLeg (arc j) (cut j)) ∩
          model.symm '' T.pointSet Schoenflies.segmentDrawing = {arc j (cut j)}) := by
  classical
  obtain ⟨root,rootInside⟩ := connected.nonempty
  obtain ⟨extra,extraInside,extraDistinct⟩ := exists_nearby_point openU rootInside
  let Tip := Option {j : J // arc j 1 ≠ root}
  let point : Tip → Plane := fun j => j.elim extra (fun j => arc j.val 1)
  have pointIn (j : Tip) : point j ∈ U := by
    rcases j with _ | ⟨j,_⟩
    · exact extraInside
    · exact tip j
  have pointNe (j : Tip) : point j ≠ root := by
    rcases j with _ | ⟨_,distinct⟩
    · exact extraDistinct
    · exact distinct
  obtain ⟨pieces,nondeg,compact,joined,within,rootOn,pointsOn⟩ :=
    Schoenflies.exists_preconnected_segment_cover (model.isOpenMap _ openU)
      (connected.isConnected.isPreconnected.image model model.continuous.continuousOn) ⟨root,rootInside,rfl⟩
      (fun j : Tip => model (point j)) (fun j => ⟨point j,pointIn j,rfl⟩)
      (fun j same => pointNe j (model.injective same).symm)
  let scaffold := model.symm '' Schoenflies.cover pieces
  have avoid (j : J) : arc j 0 ∉ scaffold := by
    rintro ⟨u,inCover,read⟩
    obtain ⟨x,inside,equal⟩ := within inCover
    have same : x = arc j 0 := by
      simpa only [model.symm_apply_apply,read] using congrArg model.symm equal
    exact start j (same ▸ inside)
  have tipOn (j : J) : arc j 1 ∈ scaffold := by
    refine ⟨model (arc j 1),?_,model.symm_apply_apply _⟩
    by_cases atRoot : arc j 1 = root
    · simpa only [atRoot] using rootOn
    · exact pointsOn (some ⟨j,atRoot⟩)
  have first (j : J) :=
    exists_initialBoundaryLeg_firstContact (arc j) (injective j)
      (compact.image model.symm.continuous) (avoid j) (tipOn j)
  choose cut positive hit _ _ _ contact using first
  let _ := Fintype.ofFinite J
  let marked := model root :: Finset.univ.toList.map (fun j : J => model (arc j (cut j)))
  have markedOn {p : Schoenflies.Plane} (mark : p ∈ marked) : p ∈ Schoenflies.cover pieces := by
    rcases List.mem_cons.mp mark with rfl | leg
    · exact rootOn
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp leg
      obtain ⟨x,on,equal⟩ := hit j
      rwa [← equal,model.apply_symm_apply]
  obtain ⟨T,finite,tree,drawing,follows,vertices⟩ :=
    Schoenflies.exists_segmentSpanningTree nondeg joined ⟨_,rootOn⟩ marked (fun _ => markedOn)
  have support : model.symm '' T.pointSet Schoenflies.segmentDrawing ⊆ scaffold :=
    Set.image_mono follows
  refine ⟨T,root,cut,finite,tree,drawing,?_,vertices _ (List.mem_cons_self ..),?_⟩
  · rintro _ ⟨p,on,rfl⟩
    obtain ⟨x,inU,rfl⟩ := within (follows on)
    simpa only [model.symm_apply_apply] using inU
  · intro j
    have vertex : model (arc j (cut j)) ∈ T.vertexSet :=
      vertices _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩))
    refine ⟨positive j,vertex,Set.Subset.antisymm ?_ ?_⟩
    · rw [← contact j]
      exact Set.inter_subset_inter_right _ support
    · rintro p rfl
      refine ⟨⟨1,by simp [initialBoundaryLeg]⟩,?_⟩
      exact ⟨model (arc j (cut j)),Graph.vertexSet_subset_pointSet vertex,model.symm_apply_apply _⟩

end PlanarHom.MultiGraph
