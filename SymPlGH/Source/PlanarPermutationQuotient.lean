module

public import SymPlGH.Source.Map.MapForwardOrbitTour
public import PlanarHom.FinitePermutationCycleTransport
public import PlanarHom.PlanarSeparatedTreeQuotient
public import PlanarHom.RootedInsertionOrderByDepth

/-!
A permutation edge joins each vertex to its successor in a plane multigraph.
Opening each permutation cycle at one edge gives disjoint paths for the
geometric contraction. The other edge occurrences keep their original labels.
-/

@[expose] public section

namespace PlanarHom.MultiGraph

open SymPlGH.Source (MapCode)
open SymPlGH.Source.Permutation (OrbitQuotient)
open PlanarHom.FinitePermutationCycles

noncomputable section

variable {V F : Type*} [Fintype V]

private def orbitVertices (p : Equiv.Perm V) (seed : V) : List V :=
  let index := Fintype.equivFin V
  (MapCode.orbitPortList (index.permCongr p) (index seed)).map index.symm

private theorem conjugate_step (p : Equiv.Perm V) (a : V) :
    (Fintype.equivFin V).permCongr p (Fintype.equivFin V a) =
      Fintype.equivFin V (p a) := by
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]

private theorem conjugate_iterate (p : Equiv.Perm V) (seed : V) (j : ℕ) :
    (((Fintype.equivFin V).permCongr p)^[j]) (Fintype.equivFin V seed) =
      Fintype.equivFin V ((p^[j]) seed) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply', ih, conjugate_step]

private theorem orbitVertices_pos (p : Equiv.Perm V) (seed : V) :
    0 < (orbitVertices p seed).length := by
  rw [orbitVertices, List.length_map]
  exact MapCode.orbitPortList_nonempty _ _

private theorem orbitVertices_nodup (p : Equiv.Perm V) (seed : V) :
    (orbitVertices p seed).Nodup := by
  exact (MapCode.orbitPortList_nodup _ _).map (Fintype.equivFin V).symm.injective

private theorem orbitVertices_mem_iff (p : Equiv.Perm V) (seed x : V) :
    x ∈ orbitVertices p seed ↔ p.SameCycle seed x := by
  let index := Fintype.equivFin V
  have hmem : x ∈ orbitVertices p seed ↔
      index x ∈ MapCode.orbitPortList (index.permCongr p) (index seed) := by
    change x ∈ (MapCode.orbitPortList _ _).map index.symm ↔ _
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      rwa [Equiv.apply_symm_apply]
    · intro hx
      exact List.mem_map.mpr ⟨index x, hx, index.symm_apply_apply x⟩
  rw [hmem, MapCode.mem_orbitPortList_iff_sameCycle]
  exact (sameCycle_iff_of_step p (index.permCongr p) index
    (fun v => (conjugate_step p v).symm) seed x).symm

private theorem orbitVertices_eq_range (p : Equiv.Perm V) (seed : V) :
    orbitVertices p seed =
      (List.range (orbitVertices p seed).length).map (fun j => (p^[j]) seed) := by
  unfold orbitVertices
  simp only [List.length_map]
  conv_lhs =>
    rw [MapCode.orbitPortList_eq_range_iterate]
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, conjugate_iterate, Equiv.symm_apply_apply]

private theorem orbitVertices_get (p : Equiv.Perm V) (seed : V)
    (j : ℕ) (hj : j < (orbitVertices p seed).length) :
    (orbitVertices p seed)[j] = (p^[j]) seed := by
  have h := congrArg (fun xs : List V => xs[j]?) (orbitVertices_eq_range p seed)
  have hj' : j < (List.range (orbitVertices p seed).length).length := by
    simpa only [List.length_range] using hj
  simpa only [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_eq_getElem hj',
    List.getElem_range, Option.map_some, Option.some.injEq] using h

private def orbitDepth (p : Equiv.Perm V) (seed v : V) : ℕ := by
  classical
  exact (orbitVertices p seed).idxOf v

private theorem orbitVertices_idxOf (p : Equiv.Perm V) (seed : V) (j : ℕ)
    (hj : j < (orbitVertices p seed).length) :
    orbitDepth p seed ((p^[j]) seed) = j := by
  classical
  rw [orbitDepth, ← orbitVertices_get p seed j hj]
  exact (orbitVertices_nodup p seed).idxOf_getElem j hj

omit [Fintype V] in
private theorem apply_iterate (p : Equiv.Perm V) (seed : V) (j : ℕ) :
    p ((p^[j]) seed) = (p^[j + 1]) seed :=
  (Function.iterate_succ_apply' p j seed).symm

private def orbitPath (p : Equiv.Perm V) (seed : V) : List (V ⊕ F) :=
  (List.range ((orbitVertices p seed).length - 1)).map (fun j => .inl ((p^[j]) seed))

private theorem mem_orbitPath_iff (p : Equiv.Perm V) (seed : V) (edge : V ⊕ F) :
    edge ∈ orbitPath p seed ↔
      ∃ j, j < (orbitVertices p seed).length - 1 ∧ .inl ((p^[j]) seed) = edge := by
  simp only [orbitPath, List.mem_map, List.mem_range]

private theorem orbitPath_order (G : MultiGraph V (V ⊕ F))
    (p : Equiv.Perm V) (seed : V)
    (src : ∀ v, G.src (.inl v) = v) (dst : ∀ v, G.dst (.inl v) = p v) :
    G.RootedInsertionOrder seed (orbitPath p seed) := by
  classical
  let depth := orbitDepth p seed
  have hn : 0 < (orbitVertices p seed).length := orbitVertices_pos p seed
  have hsrc (j : ℕ) (hj : j < (orbitVertices p seed).length - 1) :
      depth (G.src (.inl ((p^[j]) seed))) = j := by
    rw [src]
    exact orbitVertices_idxOf p seed j (by omega)
  have hdst (j : ℕ) (hj : j < (orbitVertices p seed).length - 1) :
      depth (G.dst (.inl ((p^[j]) seed))) = j + 1 := by
    rw [dst, apply_iterate p]
    exact orbitVertices_idxOf p seed (j + 1) (by omega)
  apply G.rootedInsertionOrder_of_depth depth seed
  · intro e he
    obtain ⟨j, hj, rfl⟩ := (mem_orbitPath_iff _ _ _).mp he
    rw [hsrc j hj, hdst j hj]
  · rw [orbitPath, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < (orbitVertices p seed).length - 1 := by simpa only [List.length_range] using hi
    have hj' : j < (orbitVertices p seed).length - 1 := by simpa only [List.length_range] using hj
    rw [List.getElem_range, List.getElem_range, hdst i hi', hdst j hj']
    omega
  · intro e he
    obtain ⟨j, hj, rfl⟩ := (mem_orbitPath_iff _ _ _).mp he
    by_cases hj0 : j = 0
    · subst j
      exact Or.inl (src seed)
    · right
      refine ⟨.inl ((p^[j - 1]) seed),
        (mem_orbitPath_iff _ _ _).mpr ⟨j - 1, by omega, rfl⟩, ?_⟩
      rw [dst, src, apply_iterate p, Nat.sub_add_cancel (by omega)]
  · intro e he heq
    obtain ⟨j, hj, rfl⟩ := (mem_orbitPath_iff _ _ _).mp he
    have hr : depth seed = 0 := orbitVertices_idxOf p seed 0 hn
    have hd := hdst j hj
    rw [heq, hr] at hd
    omega
  · rw [orbitPath, List.map_map]
    apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
    intro i hi j hj he
    have hi' : i < (orbitVertices p seed).length - 1 := List.mem_range.mp hi
    have hj' : j < (orbitVertices p seed).length - 1 := List.mem_range.mp hj
    have hd := congrArg depth he
    change depth (G.dst (.inl ((p^[i]) seed))) =
      depth (G.dst (.inl ((p^[j]) seed))) at hd
    rw [hdst i hi', hdst j hj'] at hd
    omega

private theorem orbitPath_vertices (G : MultiGraph V (V ⊕ F))
    (p : Equiv.Perm V) (seed v : V)
    (src : ∀ v, G.src (.inl v) = v) (dst : ∀ v, G.dst (.inl v) = p v) :
    v ∈ G.rootedEdgeVertexSet seed (orbitPath p seed) ↔ p.SameCycle seed v := by
  simp only [rootedEdgeVertexSet, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_iUnion, Set.mem_insert_iff, mem_orbitPath_iff]
  constructor
  · rintro (rfl | ⟨edge, ⟨j, hj, rfl⟩, h⟩)
    · exact Equiv.Perm.SameCycle.refl p _
    · rw [src, dst, apply_iterate p] at h
      apply (orbitVertices_mem_iff p seed v).mp
      rcases h with rfl | rfl
      · exact (orbitVertices_get p seed j (by omega)) ▸ List.getElem_mem _
      · exact (orbitVertices_get p seed (j + 1) (by omega)) ▸ List.getElem_mem _
  · intro h
    have hv := (orbitVertices_mem_iff p seed v).mpr h
    rw [orbitVertices_eq_range] at hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    have hj' := List.mem_range.mp hj
    by_cases hz : j = 0
    · subst j
      exact Or.inl rfl
    · refine Or.inr ⟨.inl ((p^[j - 1]) seed), ⟨j - 1, by omega, rfl⟩, Or.inr ?_⟩
      rw [dst, apply_iterate p, Nat.sub_add_cancel (by omega)]

/-- Contract each permutation orbit in a plane multigraph and keep every
edge from the other summand as a separate occurrence. -/
theorem planar_quotient_of_permutationEdges [Finite F]
    (G : MultiGraph V (V ⊕ F)) (p : Equiv.Perm V) (plane : G.Planar)
    (src : ∀ v, G.src (.inl v) = v) (dst : ∀ v, G.dst (.inl v) = p v) :
    (G.quotientGraph (fun v => (⟦v⟧ : OrbitQuotient p)) (Sum.inr : F → V ⊕ F)).Planar := by
  classical
  obtain ⟨D⟩ := plane.exists_polygonalDrawing
  let root : OrbitQuotient p → V := Quotient.out
  let edges (q : OrbitQuotient p) := (orbitPath p (root q) : List (V ⊕ F))
  have hvertex (q : OrbitQuotient p) (v : V) :
      v ∈ G.rootedEdgeVertexSet (root q) (edges q) ↔ (⟦v⟧ : OrbitQuotient p) = q := by
    rw [orbitPath_vertices G p (root q) v src dst]
    constructor
    · intro hv
      exact (Quotient.sound hv.symm).trans (Quotient.out_eq q)
    · intro h
      exact Quotient.exact ((Quotient.out_eq q).trans h.symm)
  apply D.planar_quotient_of_separated_trees root edges
  · intro q
    exact orbitPath_order G p (root q) src dst
  · intro q r hqr
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact hqr (((hvertex q v).mp hv).symm.trans ((hvertex r v).mp hw))
  · exact Quotient.mk_surjective
  · exact Sum.inr_injective
  · intro v w
    simp only [D.drawing.point_mem_drawnTreeSupport_iff, hvertex]
    constructor
    · intro he
      exact Or.inr ⟨⟦v⟧, rfl, he.symm⟩
    · rintro (rfl | ⟨q, hv, hw⟩)
      · rfl
      · exact hv.trans hw.symm
  · intro e q h
    obtain ⟨_, _, he⟩ := (mem_orbitPath_iff p (root q) _).mp h
    cases he

end
end PlanarHom.MultiGraph
