module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanDrop

/-!
# The cleaned state is the state with every ghost removed at once (proof of Theorem 14.10)

Removing the ghosts one at a time (`dropGhosts`) ends in a state similar to the state with every ghost removed at
once (`dropGhosts_similar_canonU`), and the cleaning of a marked state is similar to its canonical cleaned state
(`clean_similar_canon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]
variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **Removing the first ghost keeps the cleaned state**, up to similarity. -/
theorem canonU_dropGhost {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : ((st.dropGhost Kt).canonU Kt).Similar Kt.dim (st.canonU Kt) := by
  unfold OState.dropGhost
  split
  · rename_i h
    obtain ⟨pre, post, v, hv, hg, hgv, hgo⟩ := ghostVerts_split (List.any_eq_true.mp h)
    exact canonU_dropGhost₁ hu hv hg hgv hgo hp
  · cases hge : st.ghostEdge with
    | none =>
        refine OState.Similar.refl _ fun L hL w hw => uinv_face_white hu (L := L) ?_ w hw
        have e : (st.canonU Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
          simp only [OState.canonU, List.map_map, Function.comp_def]
        rw [e] at hL
        exact hL
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        exact canonU_dropFringe₁ hu he hg hp

/-- **Removing the first ghost keeps the unmarked invariant.** -/
theorem uinv_dropGhost' {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : UInv Kt letters decs PM (st.dropGhost Kt) := by
  unfold OState.dropGhost
  split
  · rename_i h
    obtain ⟨pre, post, v, hv, hg, hgv, hgo⟩ := ghostVerts_split (List.any_eq_true.mp h)
    exact uinv_dropGhost₁ hu hv hg hgv hgo hp
  · cases hge : st.ghostEdge with
    | none => exact hu
    | some e =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        exact uinv_dropFringe₁ hu hp he hg

/-- **Removing every ghost keeps the unmarked invariant.** -/
theorem uinv_dropGhosts' {st : OState D} (hu : UInv Kt letters decs PM st) {ds₀ : List D}
    (hp : st.pieces = [.face ds₀]) : UInv Kt letters decs PM (st.dropGhosts Kt) := by
  unfold OState.dropGhosts
  induction ghostSize st generalizing st with
  | zero => exact hu
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (uinv_dropGhost' hu hp) (by rw [(dropGhost_kept Kt st).2.2.1]; exact hp)

/-- A state with no ghost has no ghosts to remove. -/
theorem ghostList_of_noGhost {X : OState D} (hng : NoGhost X) : X.ghostList = [] := by
  unfold OState.ghostList
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.flatMap_eq_nil_iff]
  exact ⟨fun v hv => (CTree.gclean_of_noGhost (hng.1 v hv)).2, fun e he => (fringeClean_of_none (hng.2 e he)).2⟩

theorem canonBase_of_noGhost {X : OState D} (hng : NoGhost X) : X.canonBase = X := by
  have hGL : X.ghostLegsAll = [] := by unfold OState.ghostLegsAll; rw [ghostList_of_noGhost hng]; rfl
  have hv : X.verts.map (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) = X.verts := by
    conv_rhs => rw [← List.map_id X.verts]
    refine List.map_congr_left fun v hv => ?_
    rw [(CTree.gclean_of_noGhost (hng.1 v hv)).1]
    rfl
  have hf : (fun e => if e ∈ X.blacks.flatten then fringeClean (X.fringes e) else X.fringes e) = X.fringes := by
    funext e
    split
    · rename_i he; exact (fringeClean_of_none (hng.2 e he)).1
    · rfl
  have hs : (fun d => (X.seg d).filter (ghostKeep X.ghostLegsAll)) = X.seg := by
    funext d
    rw [hGL]
    refine List.filter_eq_self.mpr fun x _ => ?_
    cases x <;> simp [ghostKeep]
  have hl : (X.legs.filter fun n => !decide (n ∈ X.ghostLegsAll)) = X.legs := by
    rw [hGL]; simp
  unfold OState.canonBase
  rw [hv, hf, hs, hl]

theorem ghostCapMap_nil (ldim : ℕ → ℕ) {N : List ℕ} (hnd : N.Nodup) (R : List ℕ → ℂ) {l : List ℕ}
    (hl : l.length = N.length) : ghostCapMap ldim [] N N R l = R l := by
  unfold ghostCapMap
  rw [ghostCapV_nil, map_assign _ N l hnd hl]

/-- **A state with no ghost is similar to its cleaned state.** -/
theorem similar_canonU_of_noGhost {X : OState D} (hu : UInv Kt letters decs PM X) {ds₀ : List D}
    (hp : X.pieces = [.face ds₀]) (hng : NoGhost X) : X.Similar Kt.dim (X.canonU Kt) := by
  have hcb := canonBase_of_noGhost hng
  have hG := ghostList_of_noGhost hng
  have hds : ds₀ ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hS : ∀ {Y : OState D}, Y = X → X.Similar Kt.dim Y → X.Similar Kt.dim Y := fun _ h => h
  refine ⟨rfl, ?_, List.Perm.refl _, rfl, rfl, fun d _ => ?_, ?_, rfl, ?_, List.Perm.refl _,
    fun L hL w hw => uinv_face_white hu hL w hw, fun l hl => ?_, ⟨(X.canonU Kt).whites, List.Perm.refl _, ?_⟩⟩
  · show X.verts.Perm X.canonBase.verts; rw [hcb]
  · show X.seg d = X.canonBase.seg d; rw [hcb]
  · show X.fringes = X.canonBase.fringes; rw [hcb]
  · show X.legs.Perm X.canonBase.legs; rw [hcb]
  · show X.outerMap l = ghostCapMap _ X.ghostList (itemLegs X.frame.outerReading)
      (itemLegs X.canonBase.frame.outerReading) X.outerMap l
    rw [hcb, hG]
    have hnd : (itemLegs X.frame.outerReading).Nodup := by
      rw [OState.outerReading_face hp]
      unfold afterMark
      rw [itemLegs_rotate]
      exact List.nodup_rotate.mpr (uinv_reading_legs_nodup hu hds)
    refine (ghostCapMap_nil _ hnd _ ?_).symm
    have := List.Forall₂.length_eq hl
    simp only [List.length_map] at this
    exact this.symm
  · show List.Forall₂ _ X.whites (X.whites.map _)
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun w hw => ⟨rfl, fun l hl => ?_⟩
    have hL : w.ds ∈ X.whites.map (·.ds) ++ facePieces X.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hw)
    show w.R l = ghostCapMap _ X.ghostList (itemLegs (X.deco.reading w.ds))
      (itemLegs (X.canonBase.deco.reading w.ds)) w.R l
    rw [hcb, hG]
    refine (ghostCapMap_nil _ (uinv_reading_legs_nodup hu hL) _ ?_).symm
    have := List.Forall₂.length_eq hl
    simp only [List.length_map] at this
    exact this.symm

/-- **Removing the ghosts one at a time keeps the cleaned state**, up to similarity. -/
theorem canonU_iterate :
    ∀ (n : ℕ) {st : OState D} (_ : UInv Kt letters decs PM st) {ds₀ : List D} (_ : st.pieces = [.face ds₀]),
      (((OState.dropGhost Kt)^[n] st).canonU Kt).Similar Kt.dim (st.canonU Kt)
  | 0, st, hu, _, _ => by
    show (st.canonU Kt).Similar Kt.dim (st.canonU Kt)
    exact OState.Similar.refl _ fun L hL w hw => uinv_face_white hu (L := L) (by
      have e : (st.canonU Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
        simp only [OState.canonU, List.map_map, Function.comp_def]
      rw [e] at hL
      exact hL) w hw
  | n + 1, st, hu, ds₀, hp => by
      rw [Function.iterate_succ_apply]
      have hu₁ := uinv_dropGhost' hu hp
      exact (canonU_iterate n hu₁ (by rw [(dropGhost_kept Kt st).2.2.1]; exact hp)).trans
        (canonU_dropGhost hu hp)

/-- **Removing every ghost gives the state with every ghost removed at once**, up to similarity. -/
theorem dropGhosts_similar_canonU {st : OState D}
    (hu : UInv Kt letters decs PM st) {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    (st.dropGhosts Kt).Similar Kt.dim (st.canonU Kt) := by
  have hu' := uinv_dropGhosts' hu hp
  have hp' : (st.dropGhosts Kt).pieces = [.face ds₀] := by rw [dropGhosts_pieces]; exact hp
  exact (similar_canonU_of_noGhost hu' hp' (dropGhosts_noGhost Kt st)).trans (canonU_iterate _ hu hp)

/-- **The cleaning of a state is similar to its canonical cleaned state** (`OState.canon`): the marks stripped and
every ghost removed at once. -/
theorem clean_similar_canon {s : OState D}
    (hu : UInv Kt letters decs PM s.strip) {ds : List D} (hp : s.pieces = [.face ds]) :
    ((s.strip).dropGhosts Kt).Similar Kt.dim (s.canon Kt) :=
  dropGhosts_similar_canonU hu (ds₀ := ds) hp

end SymPlGH.Decision.Even.Open
