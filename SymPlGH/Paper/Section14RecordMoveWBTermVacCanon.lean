module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacCanonReads

/-!
# The canonical cleaned state across the vacuum step (proof of Theorem 14.10)

When the vacuum of the disk leaves it across the stem of `r` (`OState.vacExit`), the canonical cleaned state after
the step (`OState.canon`) is similar to the vacuum step read by names (`OState.vacExitN`) on the canonical cleaned
state before it (`OState.vacCanon`, `OState.vacExit_canon_similar`). The tree of the vertex is cleaned with the
strip of the vacuum at the leaf `k` of `r` (a subtree holding `k` is never a ghost, so the ghosts are unchanged), the
new names `a₁`, `a₂` are no ghost legs and survive the filters of the white corners and the legs, and the capping
of every region map at the ghosts, by names, commutes with the step. The disk of the canonical state reads `Φd`
capped at the ghosts reading it (`OState.vacDiskCap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The record with its tree cleaned: the marks made trivial and every ghost child removed. -/
def VRec.canonTree (v : VRec D) : VRec D := ⟨v.root, v.ds, v.tree.stripMarks.gclean⟩

namespace OState

/-- **The map of the disk `Ld` of the canonical cleaned state**: `Φd` capped by names at the ghosts reading the
disk. -/
def vacDiskCap (Kt : OpenKit) (s : OState D) (Ld : List D) (Φd : List ℕ → ℕ → ℂ) : List ℕ → ℕ → ℂ :=
  fun L a => ghostCapMap (fun n => Kt.dim (s.strip.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading Ld))
    (itemLegs (s.strip.canonBase.deco.reading Ld)) (fun L' => Φd L' a) L

/-- **The vacuum step on the canonical cleaned state**: the step read by names, with the records cleaned and the
disk `Ld` reading `Φd` capped at its ghosts. -/
def vacCanon (Kt : OpenKit) (s : OState D) (pre post : List (VRec D)) (v₀ : D) (ds : List D) (T₀ : CTree) (r : D)
    (M : Letter) (a₁ a₂ : ℕ) (Φd : List ℕ → ℕ → ℂ) (vac : Letter → ℕ → ℂ) (Ld : List D) : OState D :=
  (s.canon Kt).vacExitN (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M a₁ a₂
    (s.vacDiskCap Kt Ld Φd) vac

end OState

theorem itemLegs_strip_reading (st : OState D) (L : List D) :
    itemLegs (st.strip.deco.reading L) = itemLegs (st.deco.reading L) := by
  rw [OState.strip_deco, Deco.stripSeg_reading, itemLegs_filter_notMark]

/-- A two-step map of a list and a two-step map of the same list are related member by member. -/
theorem forall₂_map_map {α β γ δ ε : Type} {X : List α} {f₁ : α → β} {f₂ : β → γ} {g₁ : α → δ} {g₂ : δ → ε}
    {R : γ → ε → Prop} (h : ∀ x ∈ X, R (f₂ (f₁ x)) (g₂ (g₁ x))) :
    List.Forall₂ R ((X.map f₁).map f₂) ((X.map g₁).map g₂) := by
  rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr h

section Canon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}
  {s : OState D} (inv : StateInv Kt letters decs PM s) {pre post : List (VRec D)} {v₀ : D} {ds : List D}
  {T₀ : CTree} {r : D} {M : Letter} {a₁ a₂ : ℕ} {Φd : List ℕ → ℕ → ℂ} {vac : Letter → ℕ → ℂ}
  (sp : VacSpot s pre post v₀ ds T₀ r a₁ a₂)

include inv sp in
/-- **The ghosts are unchanged by the vacuum step.** -/
theorem vacExit_ghostList :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostList = s.strip.ghostList := by
  have hk := inv.cname_mark r sp.black
  have hv : (s.vacTree T₀ r M a₁ a₂).stripMarks.ghosts = T₀.stripMarks.ghosts :=
    vacStrip_ghosts_canon T₀ M a₁ a₂ hk.1 hk.2
  unfold OState.ghostList
  congr 1
  show ((pre ++ ⟨v₀, ds, s.vacTree T₀ r M a₁ a₂⟩ :: post).map
      fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap (fun v => v.tree.ghosts) =
    (s.verts.map fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).flatMap (fun v => v.tree.ghosts)
  rw [sp.verts]
  simp only [List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons, hv]

include inv in
/-- **A name that is no leg of the state and of no fringe is no ghost leg.** -/
theorem not_mem_ghostLegs {a : ℕ} (ha : a ∉ s.legs) (hf : ∀ e, a ∉ intervalLegs (s.fringes e)) :
    a ∉ s.strip.ghostList.flatMap CTree.legs := by
  intro h
  obtain ⟨g, hg, hn⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨v, hv, hgv⟩ := List.mem_flatMap.mp hg
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have h₁ : a ∈ (CTree.stripMarks u.tree).legs :=
      (ghosts_subperm_legs _).subset (List.mem_flatMap.mpr ⟨g, hgv, hn⟩)
    rw [CTree.legs_stripMarks] at h₁
    exact ha (inv.tree_legs hu a h₁)
  · obtain ⟨e, -, hge⟩ := List.mem_flatMap.mp hg
    exact hf e ((fringeGhosts_subperm _).subset (List.mem_flatMap.mpr ⟨g, hge, hn⟩))

include inv in
/-- **A name that is no leg of the state and of no fringe is read by no face of the canonical state.** -/
theorem not_mem_canon_reading {a : ℕ} (ha : a ∉ s.legs) (hf : ∀ e, a ∉ intervalLegs (s.fringes e)) {L : List D}
    (hL : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces) : a ∉ itemLegs ((s.canon Kt).deco.reading L) := by
  obtain ⟨cyc, col⟩ := inv.white_face hL
  intro h
  rw [mem_itemLegs'] at h
  rcases Deco.mem_reading' _ h with ⟨w, -, hx⟩ | ⟨w', hw', hx⟩
  · obtain ⟨n, hn, e⟩ := List.mem_map.mp hx
    cases e
    change a ∈ ((if s.S.right w ∈ s.blacks.flatten then fringeClean (s.fringes (s.S.right w))
      else s.fringes (s.S.right w))).flatMap (fun f => f.2.legs) at hn
    split_ifs at hn
    · exact hf _ (by unfold intervalLegs; exact (fringe_legs_perm _).symm.subset (List.mem_append_left _ hn))
    · exact hf _ (by unfold intervalLegs; exact hn)
  · change Sum.inl a ∈ ((s.seg (s.S.right w')).filter notMark).filter (ghostKeep s.strip.ghostLegsAll) at hx
    have hx' : Sum.inl a ∈ s.seg (s.S.right w') := List.mem_of_mem_filter (List.mem_of_mem_filter hx)
    obtain ⟨v, hv, -, -, hn⟩ := inv.seg_leg_tree (inv.right_white cyc col hw').1 hx'
    exact ha (inv.tree_legs hv a hn)

variable (Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac)

/-- The white corners of the canonical state after the vacuum step. -/
theorem vacExit_canon_seg (h₁ : a₁ ∉ s.strip.ghostLegsAll) (h₂ : a₂ ∉ s.strip.ghostLegsAll)
    (hgl : (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll = s.strip.ghostLegsAll) (d : D) :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.seg d =
      ((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M
        a₁ a₂).seg d := by
  show (((s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).seg d).filter notMark).filter
      (ghostKeep (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll) = _
  rw [OState.vacExit₁_seg, OState.vacExit₁_seg, hgl]
  have eS : (s.canon Kt).S = s.S := rfl
  have eg : ∀ x, (s.canon Kt).seg x = ((s.seg x).filter notMark).filter (ghostKeep s.strip.ghostLegsAll) :=
    fun _ => rfl
  simp only [eS, eg]
  have k₁ : ghostKeep s.strip.ghostLegsAll (Sum.inl a₁) = true := by simp [ghostKeep, h₁]
  have k₂ : ghostKeep s.strip.ghostLegsAll (Sum.inl a₂) = true := by simp [ghostKeep, h₂]
  have m₁ : notMark (Sum.inl a₁) = true := by simp [notMark]
  have m₂ : notMark (Sum.inl a₂) = true := by simp [notMark]
  split_ifs
  · rw [List.filter_cons_of_pos m₂, List.filter_cons_of_pos k₂]
  · rw [List.filter_append, List.filter_append, List.filter_singleton, m₁, cond_true, List.filter_singleton, k₁,
      cond_true]
  · rfl

/-- The decorations of the canonical state after the vacuum step. -/
theorem vacExit_canon_deco (h₁ : a₁ ∉ s.strip.ghostLegsAll) (h₂ : a₂ ∉ s.strip.ghostLegsAll)
    (hgl : (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll = s.strip.ghostLegsAll) :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.deco =
      ((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M
        a₁ a₂).deco := by
  have e := funext (vacExit_canon_seg Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac h₁ h₂ hgl)
  unfold OState.deco
  rw [e]
  rfl

/-- The legs of the canonical state after the vacuum step. -/
theorem vacExit_canon_legs (h₁ : a₁ ∉ s.strip.ghostLegsAll) (h₂ : a₂ ∉ s.strip.ghostLegsAll)
    (hgl : (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll = s.strip.ghostLegsAll) :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.legs =
      ((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M
        a₁ a₂).legs := by
  show ((s.legs ++ [a₁, a₂]).filter fun n => !decide (n ∈ (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll)) =
    (s.legs.filter fun n => !decide (n ∈ s.strip.ghostLegsAll)) ++ [a₁, a₂]
  rw [hgl, List.filter_append]
  simp [h₁, h₂]

include inv sp in
/-- The records of the canonical state after the vacuum step. -/
theorem vacExit_canon_verts :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.verts =
      ((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M
        a₁ a₂).verts := by
  have hk := inv.cname_mark r sp.black
  have hv : (s.vacTree T₀ r M a₁ a₂).stripMarks.gclean =
      (s.canon Kt).vacTree T₀.stripMarks.gclean r M a₁ a₂ := vacStrip_canon T₀ M a₁ a₂ hk.1 hk.2
  show ((pre ++ ⟨v₀, ds, s.vacTree T₀ r M a₁ a₂⟩ :: post).map
      (fun v => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D))).map
      (fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)) =
    pre.map VRec.canonTree ++ ⟨v₀, ds, (s.canon Kt).vacTree T₀.stripMarks.gclean r M a₁ a₂⟩ ::
      post.map VRec.canonTree
  simp only [List.map_append, List.map_cons, List.map_map, hv]
  rfl

variable {Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac}

include inv sp in
theorem vacExit_ghostLegsAll :
    (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostLegsAll = s.strip.ghostLegsAll := by
  unfold OState.ghostLegsAll
  rw [vacExit_ghostList inv sp]

include inv sp in
/-- **A white face across the step**: the capping of its map after the step is the step by names on its capped
map. -/
theorem vacExit_canon_white {Ld : List D} (hLd : Ld ∈ s.whites.map (·.ds)) (hLr : s.S.right (s.S.left r) ∈ Ld)
    {L : List D} (hL : L ∈ s.whites.map (·.ds)) (R : List ℕ → ℂ) (l : List ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostList
        (itemLegs ((s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.deco.reading L))
        (itemLegs ((s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.deco.reading L))
        (OState.vacMap M a₁ a₂ Φd vac (itemLegs ((s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading L)) R) l =
      vacMapN M a₁ a₂ (s.vacDiskCap Kt Ld Φd) vac (itemLegs ((s.canon Kt).deco.reading L))
        (itemLegs (((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds
          T₀.stripMarks.gclean r M a₁ a₂).deco.reading L))
        (ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs (s.strip.deco.reading L))
          (itemLegs (s.strip.canonBase.deco.reading L)) R) l := by
  have h₁G : a₁ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₁ sp.fringe₁
  have h₂G : a₂ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₂ sp.fringe₂
  have hdeco := vacExit_canon_deco Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac h₁G h₂G (vacExit_ghostLegsAll inv sp)
  have e₁ : (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).deco = (s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco :=
    rfl
  have e₂ : s.strip.canonBase.deco = (s.canon Kt).deco := rfl
  rw [vacExit_ghostList inv sp, hdeco, itemLegs_strip_reading, itemLegs_strip_reading, e₁, e₂]
  have hLf : L ∈ s.whites.map (·.ds) ++ facePieces s.pieces := List.mem_append_left _ hL
  obtain ⟨cyc, -⟩ := inv.white_face hLf
  have sepL := sp.sep inv hLf
  have hbc := sp.b_ne_c inv
  have hs := readChangeT s pre post v₀ ds T₀ r M a₁ a₂ cyc sepL hbc
  have hc := readChangeT (s.canon Kt) (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds
    T₀.stripMarks.gclean r M a₁ a₂ cyc sepL hbc
  have hN₁ : a₁ ∉ itemLegs (s.deco.reading L) := fun h => sp.fresh₁ (inv.reading_legs hLf a₁ h)
  have hN₂ : a₂ ∉ itemLegs (s.deco.reading L) := fun h => sp.fresh₂ (inv.reading_legs hLf a₂ h)
  have hC₁ := not_mem_canon_reading (Kt := Kt) inv sp.fresh₁ sp.fringe₁ hLf
  have hC₂ := not_mem_canon_reading (Kt := Kt) inv sp.fresh₂ sp.fringe₂ hLf
  unfold ghostCapMap
  by_cases hb : s.S.left (s.S.left r) ∈ L
  · obtain ⟨A, B, e₃, e₄⟩ := hs.2.1 hb
    obtain ⟨A', B', e₃', e₄'⟩ := hc.2.1 hb
    have hLL := disk_unique inv hLf hLd hLr hb
    subst hLL
    have hΦ : s.vacDiskCap Kt L Φd = fun L₁ a => ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList
        (itemLegs (s.deco.reading L)) (itemLegs ((s.canon Kt).deco.reading L)) (fun L' => Φd L' a) L₁ := by
      unfold OState.vacDiskCap
      rw [itemLegs_strip_reading]
      rfl
    rw [hΦ]
    rw [e₃, itemLegs_append] at hN₁
    rw [e₃', itemLegs_append] at hC₁
    refine ghostCapV_vac_disk _ _ M a₁ a₂ vac Φd _ h₁G ?_ ?_ (fun ℓ => ?_) ?_ ?_ l
    · rw [e₃, e₄, itemLegs_insert, itemLegs_append]; exact mem_insert_off
    · rw [e₃, itemLegs_append]; exact hN₁
    · rw [e₃, e₄, itemLegs_insert, itemLegs_append]
      exact vacMap_disk_names M a₁ a₂ Φd vac R (fun h => hN₁ (List.mem_append_left _ h)) ℓ
    · rw [e₃', e₄', itemLegs_insert, itemLegs_append]; exact mem_insert_off
    · rw [e₄', itemLegs_insert]; simp
  · by_cases hr : r ∈ L
    · obtain ⟨A, B, e₃, e₄⟩ := hs.2.2 hr
      obtain ⟨A', B', e₃', e₄'⟩ := hc.2.2 hr
      rw [e₃, itemLegs_append] at hN₁ hN₂
      rw [e₃', itemLegs_append] at hC₁
      refine ghostCapV_vac_beyond _ _ M a₁ a₂ vac _ R h₂G ?_ ?_ (fun ℓ => ?_) ?_ ?_ ?_ l
      · rw [e₃, e₄, itemLegs_insert, itemLegs_append]; exact mem_insert_off
      · rw [e₃, itemLegs_append]; exact hN₂
      · rw [e₃, e₄, itemLegs_insert, itemLegs_append]
        refine vacMap_beyond_names M a₁ a₂ Φd vac R ?_ (fun h => hN₂ (List.mem_append_left _ h)) ℓ
        simp only [List.mem_append, List.mem_cons, not_or]
        simp only [List.mem_append, not_or] at hN₁
        exact ⟨hN₁.1, sp.ne, hN₁.2⟩
      · rw [e₃', e₄', itemLegs_insert, itemLegs_append]; exact mem_insert_off
      · rw [e₄', itemLegs_insert]
        simp only [List.mem_append, List.mem_cons, not_or]
        simp only [List.mem_append, not_or] at hC₁
        exact ⟨hC₁.1, sp.ne, hC₁.2⟩
      · rw [e₄', itemLegs_insert]; simp
    · have e₃ := hs.1 hb hr
      have e₄ := hc.1 hb hr
      refine ghostCapV_vac_same _ _ M a₁ a₂ vac _ R (fun n => by rw [e₃]) (fun ℓ => ?_) (fun n => by rw [e₄])
        (by rw [e₄]; exact hC₁) (by rw [e₄]; exact hC₂) l
      rw [e₃, vacMap_same M a₁ a₂ Φd vac R hN₁ hN₂]

include inv in
/-- The face `left (left r)` of the disk is not the outer face. -/
theorem disk_not_outer {Ld : List D} (hLd : Ld ∈ s.whites.map (·.ds)) (hLr : s.S.right (s.S.left r) ∈ Ld)
    {ds₀ : List D} (hp : s.pieces = [.face ds₀]) : s.S.left (s.S.left r) ∉ ds₀ := by
  intro h
  have hds : ds₀ ∈ s.whites.map (·.ds) ++ facePieces s.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hb := left_left_mem inv (List.mem_append_left _ hLd) hLr
  obtain ⟨-, disj⟩ := faces_nodup_parts inv
  exact disj _ (List.mem_flatten.mpr ⟨Ld, hLd, hb⟩) _
    (List.mem_flatten.mpr ⟨ds₀, by rw [hp]; exact List.mem_singleton_self _, h⟩) rfl

include inv in
theorem markOne_mem_reading {ds₀ : List D} (hp : s.pieces = [.face ds₀]) :
    Sum.inr markOne ∈ s.deco.reading ds₀ := by
  rcases inv.pieces_shape with ⟨P, hP, h₁, -⟩ | ⟨P₁, P₂, hP, -⟩
  · rw [hp] at hP
    have : P = .face ds₀ := (List.cons.inj hP).1.symm
    subst this
    exact h₁
  · rw [hp] at hP
    simp at hP

include inv sp in
/-- **The outer face across the step**: the capping of the outer map after the step is the step by names on the
capped outer map. -/
theorem vacExit_canon_outer {Ld : List D} (hLd : Ld ∈ s.whites.map (·.ds)) (hLr : s.S.right (s.S.left r) ∈ Ld)
    {ds₀ : List D} (hp : s.pieces = [.face ds₀]) (l : List ℕ) :
    ghostCapMap (fun n => Kt.dim (s.ltr n).1) (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.ghostList
        (itemLegs (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.frame.outerReading)
        (itemLegs (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.frame.outerReading)
        (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).stripMap l =
      vacMapN M a₁ a₂ (s.vacDiskCap Kt Ld Φd) vac (itemLegs (s.canon Kt).frame.outerReading)
        (itemLegs ((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds
          T₀.stripMarks.gclean r M a₁ a₂).frame.outerReading)
        (ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList (itemLegs s.strip.frame.outerReading)
          (itemLegs s.strip.canonBase.frame.outerReading) s.stripMap) l := by
  have h₁G : a₁ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₁ sp.fringe₁
  have h₂G : a₂ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₂ sp.fringe₂
  have hdeco := vacExit_canon_deco Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac h₁G h₂G (vacExit_ghostLegsAll inv sp)
  have hds : ds₀ ∈ s.whites.map (·.ds) ++ facePieces s.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  -- the outer readings
  have o₁ : (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase.frame.outerReading =
      afterMark (((s.canon Kt).vacExit₁ (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds
        T₀.stripMarks.gclean r M a₁ a₂).deco.reading ds₀) markOne := by
    rw [OState.outerReading_face (st := (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.canonBase) hp, hdeco]
  have o₂ := OState.outerReading_face (st := (s.canon Kt).vacExit₁ (pre.map VRec.canonTree)
    (post.map VRec.canonTree) v₀ ds T₀.stripMarks.gclean r M a₁ a₂) hp
  have o₃ := OState.outerReading_face (st := s.canon Kt) hp
  have o₄ : s.strip.canonBase.frame.outerReading = afterMark ((s.canon Kt).deco.reading ds₀) markOne :=
    OState.outerReading_face (st := s.strip.canonBase) hp
  rw [vacExit_ghostList inv sp, o₁, o₂, o₃, o₄]
  -- the names of the outer readings of the strips
  have n₁ : ∀ n, n ∈ itemLegs (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.frame.outerReading ↔
      n ∈ itemLegs ((s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs (st := s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac) hp, List.mem_rotate]
    rfl
  have n₂ : ∀ n, n ∈ itemLegs s.strip.frame.outerReading ↔ n ∈ itemLegs (s.deco.reading ds₀) := fun n => by
    rw [OState.strip_outerReading_legs hp, List.mem_rotate]
  -- the outer maps read by names
  have m₁ : ∀ ℓ, (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).stripMap
      ((itemLegs (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).strip.frame.outerReading).map ℓ) =
      OState.vacMap M a₁ a₂ Φd vac (itemLegs (afterMark ((s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading ds₀)
        markOne)) s.outerMap
        ((itemLegs (afterMark ((s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).deco.reading ds₀) markOne)).map ℓ) := by
    intro ℓ
    rw [stripMap_names (s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac) hp,
      OState.outerReading_face (st := s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac) hp]
    show OState.vacMap M a₁ a₂ Φd vac (itemLegs (s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂).frame.outerReading)
      s.outerMap _ = _
    rw [OState.outerReading_face (st := s.vacExit₁ pre post v₀ ds T₀ r M a₁ a₂) hp]
    rfl
  have m₂ : ∀ ℓ, s.stripMap ((itemLegs s.strip.frame.outerReading).map ℓ) =
      s.outerMap ((itemLegs (afterMark (s.deco.reading ds₀) markOne)).map ℓ) := by
    intro ℓ
    rw [stripMap_names _ hp, OState.outerReading_face hp]
  obtain ⟨cyc, -⟩ := inv.white_face hds
  have sepL := sp.sep inv hds
  have hbc := sp.b_ne_c inv
  have hs := readChangeT s pre post v₀ ds T₀ r M a₁ a₂ cyc sepL hbc
  have hc := readChangeT (s.canon Kt) (pre.map VRec.canonTree) (post.map VRec.canonTree) v₀ ds
    T₀.stripMarks.gclean r M a₁ a₂ cyc sepL hbc
  have hN₁ : a₁ ∉ itemLegs (s.deco.reading ds₀) := fun h => sp.fresh₁ (inv.reading_legs hds a₁ h)
  have hN₂ : a₂ ∉ itemLegs (s.deco.reading ds₀) := fun h => sp.fresh₂ (inv.reading_legs hds a₂ h)
  have hC₁ := not_mem_canon_reading (Kt := Kt) inv sp.fresh₁ sp.fringe₁ hds
  have hC₂ := not_mem_canon_reading (Kt := Kt) inv sp.fresh₂ sp.fringe₂ hds
  have hb := disk_not_outer inv hLd hLr hp
  unfold ghostCapMap
  by_cases hr : r ∈ ds₀
  · obtain ⟨A, B, e₃, e₄⟩ := hs.2.2 hr
    obtain ⟨A', B', e₃', e₄'⟩ := hc.2.2 hr
    have hm : Sum.inr markOne ∈ A ++ B := by rw [← e₃]; exact markOne_mem_reading inv hp
    obtain ⟨P, Q, f₁, f₂⟩ := afterMark_insert A B [Sum.inl a₂] markOne hm (by simp)
    rw [e₃, itemLegs_append] at hN₁ hN₂
    rw [e₃', itemLegs_append] at hC₁
    have hPQ : ∀ n, n ∈ itemLegs P ++ itemLegs Q ↔ n ∈ itemLegs A ++ itemLegs B := fun n => by
      rw [← itemLegs_append, ← itemLegs_append, ← f₁, mem_itemLegs_afterMark]
    refine ghostCapV_vac_beyond _ _ M a₁ a₂ vac _ s.stripMap h₂G (fun n hn => ?_) ?_ (fun ℓ => ?_)
      (fun n hn => ?_) ?_ ?_ l
    · rw [n₁, n₂, e₃, e₄, itemLegs_insert, itemLegs_append]; exact mem_insert_off n hn
    · rw [n₂, e₃, itemLegs_append]; exact hN₂
    · rw [m₁, m₂, e₃, e₄, f₁, f₂, itemLegs_insert, itemLegs_append]
      refine vacMap_beyond_names M a₁ a₂ Φd vac s.outerMap ?_ (fun h => hN₂ ((hPQ a₂).mp
        (List.mem_append_left _ h))) ℓ
      intro h
      rcases (mem_insert_off (A := itemLegs P) (B := itemLegs Q) a₁ sp.ne).mp h |> fun h' => h' with h'
      exact hN₁ ((hPQ a₁).mp h')
    · rw [mem_itemLegs_afterMark, mem_itemLegs_afterMark, e₃', e₄', itemLegs_insert, itemLegs_append]
      exact mem_insert_off n hn
    · rw [mem_itemLegs_afterMark, e₄', itemLegs_insert]
      simp only [List.mem_append, List.mem_cons, not_or]
      simp only [List.mem_append, not_or] at hC₁
      exact ⟨hC₁.1, sp.ne, hC₁.2⟩
    · rw [mem_itemLegs_afterMark, e₄', itemLegs_insert]; simp
  · have e₃ := hs.1 hb hr
    have e₄ := hc.1 hb hr
    refine ghostCapV_vac_same _ _ M a₁ a₂ vac _ s.stripMap (fun n => by rw [n₁, n₂, e₃]) (fun ℓ => ?_)
      (fun n => by rw [mem_itemLegs_afterMark, mem_itemLegs_afterMark, e₄])
      (by rw [mem_itemLegs_afterMark, e₄]; exact hC₁) (by rw [mem_itemLegs_afterMark, e₄]; exact hC₂) l
    rw [m₁, m₂, e₃, vacMap_same M a₁ a₂ Φd vac s.outerMap (fun h => hN₁ ((mem_itemLegs_afterMark _).mp h))
      (fun h => hN₂ ((mem_itemLegs_afterMark _).mp h))]

include inv sp in
/-- **The canonical cleaned state after the vacuum step is similar to the vacuum step, read by names, on the
canonical cleaned state before it** (proof of Theorem 14.10): the records cleaned with the strip of the vacuum at
the leaf of `r`, the disk `Ld` reading `Φd` capped at its ghosts. -/
theorem OState.vacExit_canon_similar {ds₀ : List D} (hp : s.pieces = [.face ds₀]) {Ld : List D}
    (hLd : Ld ∈ s.whites.map (·.ds)) (hLr : s.S.right (s.S.left r) ∈ Ld) :
    ((s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).canon Kt).Similar Kt.dim
      (s.vacCanon Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac Ld) := by
  have h₁G : a₁ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₁ sp.fringe₁
  have h₂G : a₂ ∉ s.strip.ghostList.flatMap CTree.legs := not_mem_ghostLegs inv sp.fresh₂ sp.fringe₂
  have hgl := vacExit_ghostLegsAll (Kt := Kt) (M := M) (Φd := Φd) (vac := vac) inv sp
  refine
    { base := rfl
      verts := List.Perm.of_eq (vacExit_canon_verts (Kt := Kt) (pre := pre) (post := post) (v₀ := v₀) (ds := ds) (T₀ := T₀) (r := r) (M := M) (a₁ := a₁) (a₂ := a₂) (Φd := Φd) (vac := vac) inv sp)
      blacks := List.Perm.refl _
      pieces := rfl
      cname := rfl
      seg := fun d _ => vacExit_canon_seg Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac h₁G h₂G hgl d
      fringes := rfl
      ltr := rfl
      legs := List.Perm.of_eq (vacExit_canon_legs Kt pre post v₀ ds T₀ r M a₁ a₂ Φd vac h₁G h₂G hgl)
      corners := List.Perm.refl _
      white := fun L hL w hw => ?_
      outer := fun l _ => vacExit_canon_outer inv sp hLd hLr hp l
      whites := ⟨_, List.Perm.refl _, forall₂_map_map fun w hw =>
        ⟨rfl, fun l _ => vacExit_canon_white inv sp hLd hLr (List.mem_map_of_mem hw) w.R l⟩⟩ }
  have e : ((s.vacExit pre post v₀ ds T₀ r M a₁ a₂ Φd vac).canon Kt).whites.map (·.ds) = s.whites.map (·.ds) := by
    simp only [OState.canon, OState.canonU, OState.vacExit, OState.strip, List.map_map, Function.comp_def]
  rw [e] at hL
  exact (inv.white_face hL).2 w hw

end Canon

end SymPlGH.Decision.Even.Open
