module

public import SymPlGH.Decision.Even.Open.SeedBuildMap

/-!
# The laws of the seed map of the data of a seed map

The seed map of the data (`SeedData.seedMap`) has the laws of a seed map (`SeedData.good`): its records are those of a
state, every inner white face is listed from a dart of `L`, the ports are distinct vertices of `L`, and the top corner
of each port, the corner before its root, reads the outer face, since the root of a port is two steps before its dart
on the white face through the ports.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

namespace SeedData

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (D : SeedData V A)

omit [DecidableEq A] in
/-- The orbit list of a point starts with that point. -/
theorem orbitList_cons (p : Equiv.Perm A) (z : A) : ∃ t, orbitList p z = z :: t := by
  have hl := (isCycleList_orbitList p z).length_pos
  rcases h : orbitList p z with _ | ⟨a, t⟩
  · rw [h] at hl
    exact absurd hl (by simp)
  · refine ⟨t, ?_⟩
    have h0 := orbitList_getElem p z 0 hl
    simp only [h, List.getElem_cons_zero, pow_zero, Equiv.Perm.one_apply] at h0
    rw [h0]

/-- The top corner of a vertex is the dart before its root. -/
theorem sdart_topCorner (v : V) : D.sdart (D.seedMap.topCorner v) = D.rot (D.root v) := by
  have hlen := D.two_mul_half v
  have hpos : 0 < (D.vlist v).length := (D.isCycleList_vlist v).length_pos
  have hc := (D.isCycleList_vlist v).2.2 ((D.vlist v).length - 1) (by omega)
  have h00 : (orbitList D.rot⁻¹ (D.root v))[0]'(isCycleList_orbitList _ _).length_pos = D.root v := by
    rw [orbitList_getElem]
    simp
  have h0 : (D.vlist v)[((D.vlist v).length - 1 + 1) % (D.vlist v).length]'(Nat.mod_lt _ hpos) = D.root v := by
    have he : ((D.vlist v).length - 1 + 1) % (D.vlist v).length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [he]
    exact h00
  rw [h0] at hc
  change (D.vlist v)[2 * D.half v - 1]'(by omega) = _
  rw [← hc]
  simp only [hlen]
  exact (D.rot.apply_symm_apply _).symm

/-- The seed dart of the right neighbour is the paired dart. -/
theorem sdart_seedRight (d : D.seedMap.D) : D.sdart (D.seedMap.right d) = D.pair (D.sdart d) := D.dartEquiv_right' d

/-- **The laws of the seed map.** -/
theorem good : D.seedMap.Good where
  records := D.records
  whiteStart ds hds := by
    rw [seedMap_whites] at hds
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hds
    obtain ⟨t, ht⟩ := orbitList_cons D.face (D.start x)
    refine ⟨D.sdart.symm (D.start x), t.map D.sdart.symm, by rw [faceList, ht, List.map_cons], ?_⟩
    rw [shore_seedMap, ← D.host_sdart, Equiv.apply_symm_apply]
    exact D.shore_start x
  ports_ne := D.ports_ne
  port₁_L := D.port₁_L
  port₂_L := D.port₂_L
  top₁ := by
    rw [SeedMap.mem_readCorners_iff]
    refine ⟨D.sdart.symm (D.pair (D.rot⁻¹ D.x₀)), ?_, ?_⟩
    · rw [seedMap_outer, mem_faceList, Equiv.apply_symm_apply]
      refine D.outerMin_sameCycle.trans (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
      rw [zpow_one, face_apply, D.pair_invol]
      exact D.rot.apply_symm_apply _
    · apply D.sdart.injective
      rw [sdart_seedRight, Equiv.apply_symm_apply, D.pair_invol, sdart_topCorner]
      change D.rot⁻¹ D.x₀ = D.rot (D.root D.port₁)
      rw [root_port₁]
      exact (D.rot.apply_symm_apply _).symm
  top₂ := by
    rw [SeedMap.mem_readCorners_iff]
    refine ⟨D.sdart.symm (D.pair (D.rot⁻¹ D.y₀)), ?_, ?_⟩
    · rw [seedMap_outer, mem_faceList, Equiv.apply_symm_apply]
      refine (D.outerMin_sameCycle.trans D.face₀).trans (Equiv.Perm.SameCycle.symm ⟨1, ?_⟩)
      rw [zpow_one, face_apply, D.pair_invol]
      exact D.rot.apply_symm_apply _
    · apply D.sdart.injective
      rw [sdart_seedRight, Equiv.apply_symm_apply, D.pair_invol, sdart_topCorner]
      change D.rot⁻¹ D.y₀ = D.rot (D.root D.port₂)
      rw [root_port₂]
      exact (D.rot.apply_symm_apply _).symm

end SeedData

end SymPlGH.Decision.Even.Open
