module

public import SymPlGH.Problem.ClosedDiskFamilies
public import Mathlib.Topology.Path

/-!
# The complement of finitely many disjoint closed discs

Join the two endpoints off the finite set of chart centres. In each
chart, push the path radially to a slightly larger shell, fixing the
endpoints and all portions away from that disc.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Classical Set

private def pushOffDisk (H : Plane ≃ₜ Plane) (r : ℝ) (p : Plane) : Plane :=
  let q := H.symm p
  H ((max r ‖q‖ / ‖q‖) • q)

private theorem pushOffDisk_continuousOn (H : Plane ≃ₜ Plane) (r : ℝ) :
    ContinuousOn (pushOffDisk H r) ({H 0}ᶜ) := by
  intro p away
  have ne : H.symm p ≠ 0 := fun equal => away ((H.apply_symm_apply p).symm.trans (congrArg H equal))
  have q : ContinuousAt H.symm p := H.symm.continuous.continuousAt
  have norm := q.norm
  have constant : ContinuousAt (fun _ : Plane => r) p := continuousAt_const
  have coefficient := (constant.max norm).div norm (norm_ne_zero_iff.mpr ne)
  exact (H.continuous.continuousAt.comp (coefficient.smul q)).continuousWithinAt

private theorem pushOffDisk_fixed (H : Plane ≃ₜ Plane) {r : ℝ} (positive : 0 < r) {p : Plane}
    (outside : r ≤ ‖H.symm p‖) : pushOffDisk H r p = p := by
  have ne := (positive.trans_le outside).ne'
  simp only [pushOffDisk,max_eq_right outside,div_self ne,one_smul,H.apply_symm_apply]

private theorem pushOffDisk_norm (H : Plane ≃ₜ Plane) {r : ℝ} (positive : 0 < r) {p : Plane}
    (away : p ≠ H 0) :
    ‖H.symm (pushOffDisk H r p)‖ = max r ‖H.symm p‖ := by
  have qne : H.symm p ≠ 0 := fun h => away ((H.apply_symm_apply p).symm.trans (congrArg H h))
  have normne := norm_ne_zero_iff.mpr qne
  have scale : 0 ≤ max r ‖H.symm p‖ / ‖H.symm p‖ :=
    div_nonneg (positive.le.trans (le_max_left _ _)) (norm_nonneg _)
  simp only [pushOffDisk,H.symm_apply_apply,norm_smul,Real.norm_of_nonneg scale,div_mul_cancel₀ _ normne]

private theorem centre_mem_closedDisk (H : Plane ≃ₜ Plane) :
    H 0 ∈ homeomorphicClosedDisk H :=
  ⟨0,Metric.mem_closedBall_self zero_le_one,rfl⟩

variable {J : Type} [Finite J] (H : J → Plane ≃ₜ Plane)

abbrev ClosedDiskComplement.K (i : J) := homeomorphicClosedDisk (H i)
open ClosedDiskComplement
private abbrev centres := Set.range (fun i => H i 0)
abbrev ClosedDiskComplement.exterior := (⋃ i, K H i)ᶜ

omit [Finite J] in
private theorem every_centre_mem (i : J) : H i 0 ∈ ⋃ j, K H j :=
  Set.mem_iUnion.mpr ⟨i,centre_mem_closedDisk (H i)⟩

/-- A path outside all finitely many disjoint filled discs. A wider
shell for one chart can avoid every other fill and the two endpoints. -/
theorem joinedIn_compl_homeomorphicClosedDisks
    (apart : Pairwise fun i j => Disjoint (K H i) (K H j))
    {x y : Plane} (hx : x ∈ exterior H) (hy : y ∈ exterior H) :
    JoinedIn (exterior H) x y := by
  have cx : x ∉ centres H := by rintro ⟨i,rfl⟩; exact hx (every_centre_mem H i)
  have cy : y ∉ centres H := by rintro ⟨i,rfl⟩; exact hy (every_centre_mem H i)
  have countable : (centres H).Countable := (Set.finite_range (fun i => H i 0)).countable
  have base := (countable.isPathConnected_compl_of_one_lt_rank rank_plane_gt_one).joinedIn x cx y cy
  let _ := Fintype.ofFinite J
  let goal (used : Finset J) := JoinedIn ((centres H)ᶜ ∩ (⋃ i ∈ used, K H i)ᶜ) x y
  have process (used : Finset J) : goal used := by
    induction used using Finset.induction_on with
    | empty =>
      simpa only [goal,Finset.notMem_empty,iUnion_of_empty,iUnion_empty,Set.compl_empty,Set.inter_univ] using base
    | @insert i used fresh ih =>
      let exclude := ({x,y} : Set Plane) ∪ (⋃ j : {j : J // j ≠ i}, K H j.val)
      have closed : IsClosed exclude := ((isClosed_singleton (x := x)).union (isClosed_singleton (x := y))).union
        (isCompact_iUnion (fun j : {j : J // j ≠ i} => homeomorphicClosedDisk_isCompact (H j.val))).isClosed
      have inside : K H i ⊆ excludeᶜ := by
        intro p inI forbidden
        rcases forbidden with endpoints | other
        · rcases Set.mem_insert_iff.mp endpoints with rfl | equal
          · exact hx (Set.mem_iUnion.mpr ⟨i,inI⟩)
          · have atY : p = y := Set.mem_singleton_iff.mp equal
            exact hy (Set.mem_iUnion.mpr ⟨i,atY ▸ inI⟩)
        · obtain ⟨j,inJ⟩ := Set.mem_iUnion.mp other
          exact Set.disjoint_left.mp (apart j.property) inJ inI
      obtain ⟨r,large,fit⟩ := exists_homeomorphicClosedDisk_collar (H i) closed.isOpen_compl inside
      let f := pushOffDisk (H i) r
      have fixed {p : Plane} (forbidden : p ∈ exclude) : f p = p := by
        apply pushOffDisk_fixed (H i) (zero_lt_one.trans large)
        apply le_of_not_ge
        intro near
        have inside : p ∈ H i '' Metric.closedBall (0 : Plane) r :=
          ⟨(H i).symm p,by rw [Metric.mem_closedBall,dist_zero_right]; exact near,(H i).apply_symm_apply p⟩
        exact fit inside forbidden
      have fx : f x = x := fixed (Or.inl (Set.mem_insert _ _))
      have fy : f y = y := fixed (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      obtain ⟨path,stay⟩ := ih
      have cont : ContinuousOn f (range path) := (pushOffDisk_continuousOn (H i) r).mono (by
        rintro _ ⟨t,rfl⟩ p
        exact (stay t).1 ⟨i,p.symm⟩)
      have newLocation (p : Plane) (old : p ∈ (centres H)ᶜ ∩ (⋃ j ∈ used, K H j)ᶜ) :
          f p ∈ (centres H)ᶜ ∩ (⋃ j ∈ insert i used, K H j)ᶜ := by
        have away : p ≠ H i 0 := fun same => old.1 ⟨i,same.symm⟩
        have norm : ‖(H i).symm (f p)‖ = max r ‖(H i).symm p‖ :=
          pushOffDisk_norm (H i) (zero_lt_one.trans large) away
        have offNew : f p ∉ K H i := by
          rintro ⟨q,mem,same⟩
          rw [← same,(H i).symm_apply_apply] at norm
          rw [Metric.mem_closedBall,dist_zero_right,norm] at mem
          exact large.not_ge ((le_max_left _ _).trans mem)
        have stays : f p = p ∨ f p ∉ exclude := by
          by_cases out : r ≤ ‖(H i).symm p‖
          · exact Or.inl (pushOffDisk_fixed (H i) (zero_lt_one.trans large) out)
          · right
            apply fit
            refine ⟨(H i).symm (f p), ?_, (H i).apply_symm_apply _⟩
            rw [Metric.mem_closedBall,dist_zero_right]
            change ‖(H i).symm (f p)‖ ≤ r
            rw [norm, max_eq_left (le_of_not_ge out)]
        refine ⟨?_,?_⟩
        · rintro ⟨j,atCentre⟩
          have centreIn : f p ∈ K H j := atCentre ▸ centre_mem_closedDisk (H j)
          by_cases same : j = i
          · subst j; exact offNew centreIn
          · rcases stays with equal | new
            · exact old.1 ⟨j,atCentre.trans equal⟩
            · exact new (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,same⟩,centreIn⟩))
        · intro mem
          obtain ⟨j,inJ⟩ := Set.mem_iUnion.mp mem
          obtain ⟨selected,inDisk⟩ := Set.mem_iUnion.mp inJ
          rcases Finset.mem_insert.mp selected with rfl | inUsed
          · exact offNew inDisk
          · rcases stays with same | new
            · exact old.2 (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨inUsed,same ▸ inDisk⟩⟩)
            · exact new (Or.inr (Set.mem_iUnion.mpr ⟨⟨j,fun eq => fresh (eq ▸ inUsed)⟩,inDisk⟩))
      have joined : JoinedIn ((centres H)ᶜ ∩ (⋃ j ∈ insert i used, K H j)ᶜ) (f x) (f y) :=
        ⟨path.map' cont,fun t => newLocation _ (stay t)⟩
      simpa only [goal,fx,fy] using joined
  apply (process Finset.univ).mono
  intro p hp hit
  obtain ⟨i,mem⟩ := Set.mem_iUnion.mp hit
  exact hp.2 (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_univ i,mem⟩⟩)

/-- One exterior point and the path construction give connectedness
of the entire common complement. -/
theorem isPathConnected_compl_homeomorphicClosedDisks
    (apart : Pairwise fun i j => Disjoint (K H i) (K H j))
    (inhabited : (exterior H).Nonempty) : IsPathConnected (exterior H) := by
  obtain ⟨x,hx⟩ := inhabited
  exact ⟨x,hx,fun _ hy => joinedIn_compl_homeomorphicClosedDisks H apart hx hy⟩

end PlanarHom.MultiGraph
