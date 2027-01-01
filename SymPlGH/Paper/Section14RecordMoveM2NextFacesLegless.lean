module

public import SymPlGH.Paper.Section14RecordMoveM2NextLegless
public import SymPlGH.Paper.Section14RecordMoveM2FacesNextLen

/-!
# The ghosts after the contraction without a closing have no legs (Lemma 14.8 with Lemma 14.23)

After the contraction of a clean state at a dart whose first neighbour is no leg ending nowhere, or whose moved interval
has no piece, the state has legless ghosts (`M2Run.next_leglessGhosts_nd`): in the first case the strip of the interval
above the tree of the first neighbour does not fade, in the second it has no sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}


/-- **After the contraction of a clean state without a closing the ghosts are legless**: the first neighbour does not
stand for an empty equality tensor, or the moved interval has no piece and the strip of the merged tree has no
sides. -/
theorem M2Run.next_leglessGhosts_nd (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (R : M2Run Kt K letters decs PM r nm d st) (hI : RunInvCore K r)
    (hnd : r.m2Tx d ≠ .equality .nil ∨ intervalPieces (r.m2Fz d) = []) : R.next.LeglessGhosts := by
  have hv₀ : ∀ w, st.C.faceColour (st.S.left w) = !st.C.faceColour w := fun w => st.C.colour_at_next_vertex w
  have hbx := R.black
  unfold OState.black at hbx
  have h₀ : st.C.faceColour R.x₀ = false := by
    have := hv₀ R.x₀; rw [hbx] at this
    revert this; cases st.C.faceColour R.x₀ <;> decide
  have hb₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
  have hya : st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
    unfold OState.black
    have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [hli]; exact hb₁
  have hyc : st.black (st.S.right (st.S.left R.x₀)) = true := by
    unfold OState.black
    have hc' := st.C.colourAtFace (st.S.left R.x₀)
    rw [Equiv.Perm.mul_apply] at hc'
    rw [hc']
    exact R.black
  have inv := (OState.openInv_liftAt hu R.pieces R.spot).inv
  have mv := R.spot.m2At hu R.move R.away
  refine ⟨fun v hv => ?_, fun y hy f hf => ?_⟩
  · obtain ⟨y₀, ds₀, -, hhead⟩ := R.next_verts_head
    rw [hhead] at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · -- the merged tree
      obtain ⟨va, hva, hrva, hXa⟩ := OState.m2X_spec inv mv R.black
      obtain ⟨vc, hvc, hrvc, hXc⟩ := OState.m2X'_spec inv mv R.black
      obtain ⟨ua, hua, rfl⟩ := List.mem_map.mp hva
      obtain ⟨uc, huc, rfl⟩ := List.mem_map.mp hvc
      have hroot : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).root =
          w.root := fun w => by split_ifs <;> rfl
      have hds : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).ds =
          w.ds := fun w => by split_ifs <;> rfl
      have hyua : st.S.left⁻¹ (st.S.right R.x₀) ∈ ua.root :: ua.ds := by
        rw [hroot, hds] at hrva
        have cyc : IsCycleList st.S.left⁻¹ (ua.root :: ua.ds) :=
          hu.records.vertCycle (ua.root, ua.ds) (List.mem_map.mpr ⟨ua, hua, rfl⟩)
        have h₁ : st.S.left.SameCycle ua.root (st.S.right R.x₀) :=
          Equiv.Perm.sameCycle_inv.mp (cyc.sameCycle_of_mem List.mem_cons_self hrva)
        have hraL : st.S.left.SameCycle (st.S.left⁻¹ (st.S.right R.x₀)) (st.S.right R.x₀) := ⟨1, by simp⟩
        exact uinv_mem_vert_of_sameCycle hu hua (h₁.trans hraL.symm)
      have hyuc : st.S.right (st.S.left R.x₀) ∈ uc.root :: uc.ds := by
        rw [hroot, hds] at hrvc; exact hrvc
      obtain ⟨la₁, la₂, la₃⟩ := lifted_reroot_legless hu hc R.spot.white hua hyua hya
      obtain ⟨lc₁, -, -⟩ := lifted_reroot_legless hu hc R.spot.white huc hyuc hyc
      have hX : r.m2Tx d ≠ .equality .nil → ¬ ((st.liftAt R.c).m2X R.x₀).tree.stripMarks.Fades := by
        intro hlive
        rw [hXa]
        by_cases he : ua.root = st.S.left⁻¹ (st.S.right R.x₀)
        · intro hf
          have hnil := la₃ he hf
          obtain ⟨ub, hub, hyub, hMb⟩ := R.rerootAt_merged hu hya
          have e := uinv_vert_unique hu hub hua hyub hyua
          subst e
          rw [if_pos he, hnil] at hMb
          have h₁ := RTree.eq_nil_of_toCTree _ _ (merged_copy_nil hMb)
          apply hlive
          have hea : r.m2Ra d = (R.e (st.S.left⁻¹ (st.S.right R.x₀))).val := by
            unfold Record.m2Ra
            rw [← R.hx, m2ra_enum r.graph R.e R.hL R.hR]
          unfold Record.m2Tx
          rw [hea]
          exact h₁
        · exact la₂ he
      have hT : (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks =
          .copy (.cons (.strip (intervalWord Kt (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) R.ys.reverse
            (intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀)) ((st.liftAt R.c).m2X R.x₀).tree.stripMarks)
            (.cons ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks .nil)) := rfl
      show (((st.liftAt R.c).m2Norm R.x₀).m2Merged Kt R.x₀ R.ys).tree.stripMarks.LeglessGhosts
      rw [hT]
      have hside : ((st.liftAt R.c).m2X R.x₀).tree.stripMarks.Fades →
          R.ys.reverse = [] ∧ intervalLegs (((st.liftAt R.c).m2Norm R.x₀).m2Fz R.x₀) = [] := by
        intro hf
        rcases hnd with hlive | hps
        · exact absurd hf (hX hlive)
        · obtain ⟨hys, hO, -⟩ := R.next_lens_nil hu hI hps
          refine ⟨by rw [hys]; rfl, ?_⟩
          rw [← (R.next_lens hu hI).1, hO]
      refine ⟨⟨hside, ?_⟩, ?_, trivial⟩
      · rw [hXa]; exact la₁
      · rw [hXc]; exact lc₁
    · exact CTree.leglessGhosts_of_noGhostStrip (R.next_tail_noGhostStrip hc hu hv)
  · -- the fringes along the black faces
    have hNb : ∀ x, x ∈ ((st.liftAt R.c).m2Norm R.x₀).blacks.flatten → x ∈ st.blacks.flatten := by
      intro x hx
      change x ∈ ((st.liftAt R.c).m2Blacks R.x₀).flatten at hx
      unfold OState.m2Blacks at hx
      rw [List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_rotate] at hx
        unfold OState.m2F pick at hx
        change x ∈ (st.blacks.filter (listHas (st.S.right R.x₀))).headD [] at hx
        cases hl : st.blacks.filter (listHas (st.S.right R.x₀)) with
        | nil => rw [hl] at hx; simp at hx
        | cons L rest =>
          rw [hl] at hx
          have hL : L ∈ st.blacks := (List.mem_filter.mp (by rw [hl]; exact List.mem_cons_self)).1
          exact List.mem_flatten.mpr ⟨L, hL, hx⟩
      · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
        exact List.mem_flatten.mpr ⟨L, (List.mem_filter.mp hL).1, hxL⟩
    set fl := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
    set N := (st.liftAt R.c).m2Norm R.x₀
    have hb : fl y ∈ st.blacks.flatten := by
      change y ∈ (((N.m2PLF₀ ++ [N.m2Pa R.x₀]) :: N.blacks.tail).map (pullList fl)).flatten at hy
      obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp hy
      obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
      have hyL₀ : fl y ∈ L₀ := (mem_pullList fl).mp hyL
      rcases List.mem_cons.mp hL₀ with rfl | hL₀
      · rcases List.mem_append.mp hyL₀ with h | h
        · have h' : fl y ∈ N.m2PF := List.mem_of_mem_drop (List.mem_of_mem_dropLast h)
          unfold OState.m2PF at h'
          cases hNl : N.blacks with
          | nil => rw [hNl] at h'; simp at h'
          | cons L₁ rest =>
            rw [hNl] at h'
            exact hNb _ (List.mem_flatten.mpr ⟨L₁, by rw [hNl]; exact List.mem_cons_self, h'⟩)
        · rw [List.mem_singleton] at h
          rw [h]
          exact (mem_blacks_iff_m2d hu _).2 R.faceColour_a
      · exact hNb _ (List.mem_flatten.mpr ⟨L₀, List.mem_of_mem_tail hL₀, hyL₀⟩)
    change f ∈ Function.update st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))
      (st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++ m2Renamed (N.m2Fz R.x₀) R.yf) (fl y) at hf
    by_cases hya' : fl y = st.S.right (st.S.left⁻¹ (st.S.right R.x₀))
    · rw [hya', Function.update_self] at hf
      rw [hya'] at hb
      rcases List.mem_append.mp hf with hf | hf
      · exact leglessGhosts_of_fringe (hc.1.2 _ hb) f hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        refine CTree.leglessGhosts_mapLegs _ ?_
        obtain ⟨uz, huz, hFz, -, -⟩ := R.z_tree hu
        rw [hFz] at hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · exact leglessGhosts_of_fringe (hc.1.2 _ ((mem_blacks_iff_m2d hu _).2 hb₁)) g hg
        · exact CTree.leglessGhosts_of_noGhostStrip (hc.2 uz huz)
        · exact leglessGhosts_of_fringe (hc.1.2 _ ((mem_blacks_iff_m2d hu _).2 hbx)) g hg
    · rw [Function.update_of_ne hya'] at hf
      exact leglessGhosts_of_fringe (hc.1.2 _ hb) f hf


/-- **The ghosts after the contraction, but those of the merged tree, have no legs**: the other vertex trees, the tree
of `x'` in the merged tree, and the fringes along the black faces. -/
theorem M2Run.next_legless_rest (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (R : M2Run Kt K letters decs PM r nm d st) :
    (∀ v ∈ R.next.verts.tail, v.tree.LeglessGhosts) ∧
      ((st.liftAt R.c).m2X' R.x₀).tree.stripMarks.LeglessGhosts ∧
      (∀ y ∈ R.next.blacks.flatten, ∀ f ∈ R.next.fringes y, f.2.LeglessGhosts) := by
  have hv₀ : ∀ w, st.C.faceColour (st.S.left w) = !st.C.faceColour w := fun w => st.C.colour_at_next_vertex w
  have hbx := R.black
  unfold OState.black at hbx
  have h₀ : st.C.faceColour R.x₀ = false := by
    have := hv₀ R.x₀; rw [hbx] at this
    revert this; cases st.C.faceColour R.x₀ <;> decide
  have hb₁ : st.C.faceColour (st.S.right R.x₀) = true := by rw [st.C.colourAcrossEdge, h₀]; rfl
  have hya : st.black (st.S.left⁻¹ (st.S.right R.x₀)) = true := by
    unfold OState.black
    have hli : st.S.left (st.S.left⁻¹ (st.S.right R.x₀)) = st.S.right R.x₀ := by simp
    rw [hli]; exact hb₁
  have hyc : st.black (st.S.right (st.S.left R.x₀)) = true := by
    unfold OState.black
    have hc' := st.C.colourAtFace (st.S.left R.x₀)
    rw [Equiv.Perm.mul_apply] at hc'
    rw [hc']
    exact R.black
  have inv := (OState.openInv_liftAt hu R.pieces R.spot).inv
  have mv := R.spot.m2At hu R.move R.away
  refine ⟨fun v hv => CTree.leglessGhosts_of_noGhostStrip (R.next_tail_noGhostStrip hc hu hv), ?_,
    fun y hy f hf => ?_⟩
  · obtain ⟨vc, hvc, hrvc, hXc⟩ := OState.m2X'_spec inv mv R.black
    obtain ⟨uc, huc, rfl⟩ := List.mem_map.mp hvc
    have hroot : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).root =
        w.root := fun w => by split_ifs <;> rfl
    have hds : ∀ w : VRec Dt, (if R.c ∈ w.ds then (⟨w.root, w.ds, st.liftTree w R.c⟩ : VRec Dt) else w).ds =
        w.ds := fun w => by split_ifs <;> rfl
    have hyuc : st.S.right (st.S.left R.x₀) ∈ uc.root :: uc.ds := by
      rw [hroot, hds] at hrvc; exact hrvc
    obtain ⟨lc₁, -, -⟩ := lifted_reroot_legless hu hc R.spot.white huc hyuc hyc
    rw [hXc]; exact lc₁
  · -- the fringes along the black faces
    have hNb : ∀ x, x ∈ ((st.liftAt R.c).m2Norm R.x₀).blacks.flatten → x ∈ st.blacks.flatten := by
      intro x hx
      change x ∈ ((st.liftAt R.c).m2Blacks R.x₀).flatten at hx
      unfold OState.m2Blacks at hx
      rw [List.flatten_cons, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_rotate] at hx
        unfold OState.m2F pick at hx
        change x ∈ (st.blacks.filter (listHas (st.S.right R.x₀))).headD [] at hx
        cases hl : st.blacks.filter (listHas (st.S.right R.x₀)) with
        | nil => rw [hl] at hx; simp at hx
        | cons L rest =>
          rw [hl] at hx
          have hL : L ∈ st.blacks := (List.mem_filter.mp (by rw [hl]; exact List.mem_cons_self)).1
          exact List.mem_flatten.mpr ⟨L, hL, hx⟩
      · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
        exact List.mem_flatten.mpr ⟨L, (List.mem_filter.mp hL).1, hxL⟩
    set fl := (R.move₁.cut ((st.liftAt R.c).m2Norm R.x₀).C).flag
    set N := (st.liftAt R.c).m2Norm R.x₀
    have hb : fl y ∈ st.blacks.flatten := by
      change y ∈ (((N.m2PLF₀ ++ [N.m2Pa R.x₀]) :: N.blacks.tail).map (pullList fl)).flatten at hy
      obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp hy
      obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
      have hyL₀ : fl y ∈ L₀ := (mem_pullList fl).mp hyL
      rcases List.mem_cons.mp hL₀ with rfl | hL₀
      · rcases List.mem_append.mp hyL₀ with h | h
        · have h' : fl y ∈ N.m2PF := List.mem_of_mem_drop (List.mem_of_mem_dropLast h)
          unfold OState.m2PF at h'
          cases hNl : N.blacks with
          | nil => rw [hNl] at h'; simp at h'
          | cons L₁ rest =>
            rw [hNl] at h'
            exact hNb _ (List.mem_flatten.mpr ⟨L₁, by rw [hNl]; exact List.mem_cons_self, h'⟩)
        · rw [List.mem_singleton] at h
          rw [h]
          exact (mem_blacks_iff_m2d hu _).2 R.faceColour_a
      · exact hNb _ (List.mem_flatten.mpr ⟨L₀, List.mem_of_mem_tail hL₀, hyL₀⟩)
    change f ∈ Function.update st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀)))
      (st.fringes (st.S.right (st.S.left⁻¹ (st.S.right R.x₀))) ++ m2Renamed (N.m2Fz R.x₀) R.yf) (fl y) at hf
    by_cases hya' : fl y = st.S.right (st.S.left⁻¹ (st.S.right R.x₀))
    · rw [hya', Function.update_self] at hf
      rw [hya'] at hb
      rcases List.mem_append.mp hf with hf | hf
      · exact leglessGhosts_of_fringe (hc.1.2 _ hb) f hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        refine CTree.leglessGhosts_mapLegs _ ?_
        obtain ⟨uz, huz, hFz, -, -⟩ := R.z_tree hu
        rw [hFz] at hg
        simp only [List.mem_append, List.mem_singleton] at hg
        rcases hg with (hg | rfl) | hg
        · exact leglessGhosts_of_fringe (hc.1.2 _ ((mem_blacks_iff_m2d hu _).2 hb₁)) g hg
        · exact CTree.leglessGhosts_of_noGhostStrip (hc.2 uz huz)
        · exact leglessGhosts_of_fringe (hc.1.2 _ ((mem_blacks_iff_m2d hu _).2 hbx)) g hg
    · rw [Function.update_of_ne hya'] at hf
      exact leglessGhosts_of_fringe (hc.1.2 _ hb) f hf


end SymPlGH.Paper.Section14Record
