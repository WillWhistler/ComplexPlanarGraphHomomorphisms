module

public import SymPlGH.Decision.Even.Open.StateBLRecords

/-!
# The legs of a black leaf petal as a step between frames

Lemma 14.9: the facts on the legs that the frame steps of the black leaf petal (`LPStepX`,
`LPStepY`, `LPStepYD`) read beside those of a black bigon. The summed legs of the closed tree of `u` are no leg of
another root tree, of the fringes of another black dart, of the graft at the hub or of a detached tree
(`BLBase.Kc_off_tree`, `BLBase.Kc_off_fringe`, `BLBase.Kc_off_hub`), and the content of the regions reads only
summed legs (`StateInv.content_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

section Content

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st)

include inv in
/-- **The content of the regions reads only summed legs.** -/
theorem StateInv.content_congr {ℓ ℓ' : ℕ → ℕ} (h : ∀ n ∈ st.legs, ℓ' n = ℓ n) (κ : ℕ → ℕ) :
    st.frame.regionProd ℓ' * st.frame.outerVal Kt κ ℓ' = st.frame.regionProd ℓ * st.frame.outerVal Kt κ ℓ := by
  congr 1
  · show (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ')).prod =
      (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)).prod
    congr 1
    refine List.map_congr_left fun w hw => ?_
    congr 1
    exact List.map_congr_left fun n hn =>
      h n (inv.reading_legs (List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)) n hn)
  · unfold Frame.outerVal
    congr 1
    · congr 1
      refine List.map_congr_left fun P hP => ?_
      cases P with
      | face L => rfl
      | tree m t =>
          show t.val (Kt.strand false) (κ m) κ ℓ' = t.val (Kt.strand false) (κ m) κ ℓ
          exact CTree.val_congr_legs t _ κ fun n hn => h n (inv.piece_legs hP n hn)
    · congr 1
      exact List.map_congr_left fun n hn => h n (inv.outer_legs n hn)

end Content

section Off

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {st : OState D} (inv : StateInv Kt letters decs PM st) {pl : BBPlan D} {s : Bool} (dat : BLBase st pl s)

include inv dat in
/-- **The summed legs of the closed tree are no leg of another root tree.** -/
theorem BLBase.Kc_off_tree (fresh : BBFresh Kt st pl) {v : VRec D} (hv : v ∈ st.verts)
    (hne : v ≠ ⟨st.blR pl s, [st.blU pl s], pl.blT s⟩) : ∀ n ∈ v.tree.legs, n ∉ st.blKc pl s := by
  intro n hn hKc
  unfold OState.blKc OState.blK at hKc
  rw [List.append_assoc, List.append_assoc] at hKc
  rcases List.mem_append.mp hKc with h | h
  · rw [← dat.legsU inv] at h
    exact hne (inv.tree_leg_unique hv dat.memU hn h)
  rcases List.mem_append.mp h with h | h
  · exact inv.tree_leg_not_fringe hv hn dat.u_flat h
  · exact fresh.fresh n (inv.tree_legs hv n hn) ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ h))

include inv dat in
/-- **The summed legs of the closed tree are no fringe leg of another black dart.** -/
theorem BLBase.Kc_off_fringe (fresh : BBFresh Kt st pl) {e : D} (he : e ∈ st.blacks.flatten)
    (hne : e ≠ st.blU pl s) : ∀ n ∈ intervalLegs (st.fringes e), n ∉ st.blKc pl s := by
  intro n hn hKc
  unfold OState.blKc OState.blK at hKc
  rw [List.append_assoc, List.append_assoc] at hKc
  rcases List.mem_append.mp hKc with h | h
  · exact inv.seg_leg_not_fringe (dat.white_u inv) (mem_itemLegs.mp h) he hn
  rcases List.mem_append.mp h with h | h
  · exact hne (inv.fringe_legs_ok.2 e he _ dat.u_flat n hn h)
  · exact fresh.fresh n (inv.fringe_legs he n hn) ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_left _ h))

include inv dat in
/-- The hub's dart of the bigon is not the dart of `u`. -/
theorem BLBase.hub_ne : st.S.right (st.blR pl s) ≠ st.blU pl s := by
  rw [st.right_blR]
  intro e
  have hnd := (dat.bigonCycle inv).1.nodup
  cases s
  · exact (List.nodup_cons.mp hnd).1 (by rw [show st.bbE₂ pl = pl.e₁ from e]; exact List.mem_cons_self)
  · exact (List.nodup_cons.mp hnd).1 (by rw [show pl.e₁ = st.bbE₂ pl from e]; exact List.mem_cons_self)

include dat in
/-- The hub's dart of the bigon is a dart of a black face. -/
theorem BLBase.hub_flat : st.S.right (st.blR pl s) ∈ st.blacks.flatten := by
  rw [st.right_blR]
  cases s
  · exact dat.bigon_flat.2
  · exact dat.bigon_flat.1

include inv dat in
/-- **The summed legs of the closed tree are no leg of the graft at the hub.** -/
theorem BLBase.Kc_off_hub (fresh : BBFresh Kt st pl) : ∀ n ∈ (st.blGh pl Kt s).legs, n ∉ st.blKc pl s := by
  intro n hn hKc
  rw [dat.legs_gh inv fresh] at hn
  rw [List.append_assoc] at hn
  rcases List.mem_append.mp hn with h | h
  · exact dat.Kc_off_fringe inv fresh dat.hub_flat (dat.hub_ne inv) n h hKc
  · have hC : n ∈ pl.blC₁ s ++ pl.blC₂ s := by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_reverse.mp h)
    have ndF := (pl.bl_fresh_perm s).nodup_iff.mpr fresh.fresh_nodup
    unfold OState.blKc at hKc
    rw [List.append_assoc] at hKc
    rcases List.mem_append.mp hKc with h' | h'
    · exact fresh.fresh n (dat.blK_mem inv n h') ((pl.bl_fresh_perm s).mem_iff.mp (List.mem_append_right _ hC))
    · exact (List.nodup_append.mp ndF).2.2 n h' n hC rfl

end Off

end SymPlGH.Decision.Even.Open
