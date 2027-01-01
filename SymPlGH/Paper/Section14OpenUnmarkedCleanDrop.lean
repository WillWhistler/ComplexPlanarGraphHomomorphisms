module

public import SymPlGH.Paper.Section14OpenUnmarkedCleanCanon

/-!
# Removing one ghost keeps the cleaned state (proof of Theorem 14.10)

Removing the first ghost of a state (`dropGhost`) does not change the state with every ghost removed at once, up to
similarity (`canonU_dropGhost`): the cleaned trees and fringes, the white corners and the legs are the same, and a
region map capped at the first ghost and then at the others is the map capped at all of them (`ghostCapV_step`), the
capping at the first ghost being the capping by names (`face_fact_vert`, `face_fact_fringe`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Filters -/

theorem filter_ghostKeep_twice (l : List Item) {A B C : List ℕ} (h : ∀ n, n ∈ C ↔ n ∈ A ∨ n ∈ B) :
    (l.filter (ghostKeep A)).filter (ghostKeep B) = l.filter (ghostKeep C) := by
  rw [List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  cases x with
  | inl n => by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [ghostKeep, ha, hb, h n]
  | inr _ => rfl

theorem filter_not_mem_twice (l : List ℕ) {A B C : List ℕ} (h : ∀ n, n ∈ C ↔ n ∈ A ∨ n ∈ B) :
    (l.filter fun n => !decide (n ∈ A)).filter (fun n => !decide (n ∈ B)) = l.filter fun n => !decide (n ∈ C) := by
  rw [List.filter_filter]
  refine List.filter_congr fun n _ => ?_
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;> simp [ha, hb, h n]

theorem filter_ghostKeep_congr (l : List Item) {A B : List ℕ} (h : ∀ n, Sum.inl n ∈ l → (n ∈ A ↔ n ∈ B)) :
    l.filter (ghostKeep A) = l.filter (ghostKeep B) := by
  refine List.filter_congr fun x hx => ?_
  cases x with
  | inl n => simp [ghostKeep, h n hx]
  | inr _ => rfl

theorem subperm_flatMap {α : Type} (L : List α) (f g : α → List ℕ) (h : ∀ x ∈ L, (f x).Subperm (g x)) :
    (L.flatMap f).Subperm (L.flatMap g) := by
  induction L with
  | nil => exact List.Subperm.refl _
  | cons x L ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem ghostCapV_congr_F (ldim : ℕ → ℕ) (G : List CTree) (N : List ℕ) {F F' : (ℕ → ℕ) → ℂ} (h : ∀ ℓ, F ℓ = F' ℓ)
    (ℓ : ℕ → ℕ) : ghostCapV ldim G N F ℓ = ghostCapV ldim G N F' ℓ := by
  unfold ghostCapV
  exact sumVars_congr _ _ _ _ _ fun ℓ' => by rw [h ℓ']

theorem mem_itemLegs_rotate {n : ℕ} (rd : List Item) (k : ℕ) : n ∈ itemLegs (rd.rotate k) ↔ n ∈ itemLegs rd := by
  rw [mem_itemLegs', mem_itemLegs', List.mem_rotate]

theorem mem_itemLegs_filter {n : ℕ} (rd : List Item) (gl : List ℕ) :
    n ∈ itemLegs (rd.filter (ghostKeep gl)) ↔ n ∈ itemLegs rd ∧ n ∉ gl := by
  rw [itemLegs_filter_ghostKeep, List.mem_filter]
  simp

/-- The outer content of a state with one face piece is its outer map read on the outer reading. -/
theorem outerVal_eq_map (Kt : OpenKit) (t : OState D) {ds : List D} (hp : t.pieces = [.face ds]) (κ ℓ : ℕ → ℕ) :
    t.frame.outerVal Kt κ ℓ = t.outerMap ((itemLegs t.frame.outerReading).map ℓ) := by
  unfold Frame.outerVal
  have e : t.frame.pieces = [.face ds] := hp
  rw [e]
  simp [pieceVal]
  rfl

theorem Deco.chain_congr_seg (dc dc' : Deco D) (hr : dc.right = dc'.right) (hf : dc.fringes = dc'.fringes) :
    ∀ (p : D) (L : List D), dc.seg (dc.right p) = dc'.seg (dc'.right p) →
      (∀ w ∈ L, dc.seg (dc.right w) = dc'.seg (dc'.right w)) → dc.chain p L = dc'.chain p L
  | _, [], _, _ => rfl
  | p, w :: L, hp, hs => by
      simp only [Deco.chain]
      rw [Deco.chain_congr_seg dc dc' hr hf w L (hs w List.mem_cons_self) fun x hx => hs x (List.mem_cons_of_mem _ hx)]
      show _ ++ ((dc.fringeLegs (dc.right w)).map Sum.inl ++ dc.seg (dc.right p)) =
        _ ++ ((dc'.fringeLegs (dc'.right w)).map Sum.inl ++ dc'.seg (dc'.right p))
      unfold Deco.fringeLegs
      rw [hp, hr, hf]

/-- **Two decorations with the same pairing and fringes read a face alike** when the contents of the white corners at
its darts agree. -/
theorem Deco.reading_congr_seg (dc dc' : Deco D) (hr : dc.right = dc'.right) (hf : dc.fringes = dc'.fringes) {L : List D}
    (hs : ∀ w ∈ L, dc.seg (dc.right w) = dc'.seg (dc'.right w)) : dc.reading L = dc'.reading L := by
  unfold Deco.reading
  cases hg : L.getLast? with
  | none => rfl
  | some g => exact Deco.chain_congr_seg dc dc' hr hf g L (hs g (List.mem_of_getLast? hg)) hs

/-! ## The legs of the ghosts are distinct -/

section Nodup

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {t : OState D}

theorem ghosts_subperm_legs (T : CTree) : (T.ghosts.flatMap CTree.legs).Subperm T.legs :=
  ((List.sublist_append_right _ _).subperm).trans (CTree.legs_perm_gclean T).symm.subperm

theorem fringeGhosts_subperm (fs : List (Bool × CTree)) :
    ((fringeGhosts fs).flatMap CTree.legs).Subperm (fs.flatMap fun f => f.2.legs) :=
  ((List.sublist_append_right _ _).subperm).trans (fringe_legs_perm fs).symm.subperm

/-- **The legs of the ghosts of a state are distinct.** -/
theorem uinv_ghostLegs_nodup (hu : UInv Kt letters decs PM t) : t.ghostLegsAll.Nodup := by
  have h := uinv_objLegs_nodup hu
  unfold OState.objLegs at h
  have h₁ := (List.nodup_append.mp h).1
  have hs : t.ghostLegsAll.Subperm (List.flatMap (fun v => v.tree.legs) t.verts ++
      List.flatMap (fun e => t.deco.fringeLegs e) t.blacks.flatten) := by
    unfold OState.ghostLegsAll OState.ghostList
    rw [List.flatMap_append, List.flatMap_assoc, List.flatMap_assoc]
    exact (subperm_flatMap _ _ _ fun v _ => ghosts_subperm_legs v.tree).append
      (subperm_flatMap _ _ _ fun e _ => fringeGhosts_subperm (t.fringes e))
  obtain ⟨l, hp, hsub⟩ := hs
  exact hp.nodup_iff.mp (hsub.nodup h₁)

/-- A leg of a white corner is a leg of the tree of its vertex, at that corner. -/
theorem uinv_seg_leg_tree (hu : UInv Kt letters decs PM t) {e : D} (he : t.black e = false) {n : ℕ}
    (hn : Sum.inl n ∈ t.seg e) :
    ∃ v ∈ t.verts, e ∈ v.ds ∧ n ∈ itemLegs (t.cornerItems e) ∧ n ∈ v.tree.legs := by
  obtain ⟨v, hv, hds⟩ := uinv_white_mem hu he
  have hc : t.cornerItems e = t.seg e := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [he]; decide)]
  have hni : n ∈ itemLegs (t.cornerItems e) := by
    rw [hc]
    exact mem_itemLegs.mpr hn
  refine ⟨v, hv, hds, hni, ?_⟩
  rw [CTree.legs_eq_items, hu.items v hv]
  change n ∈ itemLegs (v.ds.map t.cornerItems).flatten
  rw [itemLegs_flatten_map]
  exact List.mem_flatMap.mpr ⟨e, hds, hni⟩

theorem uinv_seg_leg_unique (hu : UInv Kt letters decs PM t) {e e' : D} (he : t.black e = false)
    (he' : t.black e' = false) {n : ℕ} (hn : Sum.inl n ∈ t.seg e) (hn' : Sum.inl n ∈ t.seg e') : e = e' := by
  obtain ⟨v, hv, hev, hni, hnv⟩ := uinv_seg_leg_tree hu he hn
  obtain ⟨v', hv', hev', hni', hnv'⟩ := uinv_seg_leg_tree hu he' hn'
  have nd := uinv_objLegs_nodup hu
  unfold OState.objLegs at nd
  have nd₁ := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have hvv : v = v' := eq_of_mem_flatMap_nodup (fun v => v.tree.legs) nd₁ hv hv' hnv hnv'
  subst hvv
  have ndT : (v.ds.flatMap fun x => itemLegs (t.cornerItems x)).Nodup := by
    have h := (List.nodup_flatMap.mp nd₁).1 v hv
    rw [CTree.legs_eq_items, hu.items v hv] at h
    change (itemLegs (v.ds.map t.cornerItems).flatten).Nodup at h
    rwa [itemLegs_flatten_map] at h
  exact eq_of_mem_flatMap_nodup (fun x => itemLegs (t.cornerItems x)) ndT hev hev' hni hni'

theorem uinv_seg_leg_not_fringe (hu : UInv Kt letters decs PM t) {e : D} (he : t.black e = false) {n : ℕ}
    (hn : Sum.inl n ∈ t.seg e) {f : D} (hf : f ∈ t.blacks.flatten) (hnf : n ∈ t.deco.fringeLegs f) : False := by
  obtain ⟨v, hv, -, -, hnv⟩ := uinv_seg_leg_tree hu he hn
  exact (uinv_legs_split hu).2 n (List.mem_flatMap.mpr ⟨v, hv, hnv⟩) (List.mem_flatMap.mpr ⟨f, hf, hnf⟩)

theorem uinv_seg_legs_nodup (hu : UInv Kt letters decs PM t) {e : D} (he : t.black e = false) :
    (itemLegs (t.seg e)).Nodup := by
  obtain ⟨v, hv, hds⟩ := uinv_white_mem hu he
  have hc : t.cornerItems e = t.seg e := by
    unfold OState.cornerItems
    rw [ite_eq_right (by rw [he]; decide)]
  have h := (List.nodup_flatMap.mp (uinv_legs_split hu).1).1 v hv
  rw [CTree.legs_eq_items, hu.items v hv] at h
  change (itemLegs (v.ds.map t.cornerItems).flatten).Nodup at h
  rw [itemLegs_flatten_map] at h
  have := (List.nodup_flatMap.mp h).1 e hds
  rwa [hc] at this

/-- **The legs read by a white face of the unmarked state are distinct.** -/
theorem uinv_reading_legs_nodup (hu : UInv Kt letters decs PM t) {L : List D}
    (hL : L ∈ t.whites.map (·.ds) ++ facePieces t.pieces) : (itemLegs (t.deco.reading L)).Nodup := by
  have col := uinv_face_white hu hL
  have hfl := uinv_fringeLegs_nodup hu
  have fnd : ∀ e ∈ t.blacks.flatten, (t.deco.fringeLegs e).Nodup := fun e he => (List.nodup_flatMap.mp hfl).1 e he
  have funiq : ∀ e ∈ t.blacks.flatten, ∀ e' ∈ t.blacks.flatten, ∀ n ∈ t.deco.fringeLegs e,
      n ∈ t.deco.fringeLegs e' → e = e' := fun e he e' he' n hn hn' =>
    eq_of_mem_flatMap_nodup _ hfl he he' hn hn'
  have white : ∀ w' ∈ L, t.black (t.S.right w') = false := fun w' hw' => by
    rw [OState.black_right]; exact col w' hw'
  have rb : ∀ w ∈ L, t.S.right w ∈ t.blacks.flatten := fun w hw => uinv_right_black hu hL hw
  have entry_nd : ∀ w ∈ L, ∀ w' ∈ L, (itemLegs (t.deco.entry w w')).Nodup := fun w hw w' hw' => by
    unfold Deco.entry
    rw [itemLegs_append, itemLegs_map_inl]
    refine List.nodup_append.mpr ⟨fnd _ (rb w hw), uinv_seg_legs_nodup hu (white w' hw'),
      fun a ha b hb e => ?_⟩
    rw [← e] at hb
    exact uinv_seg_leg_not_fringe hu (white w' hw') (mem_itemLegs.mp hb) (rb w hw) ha
  have entry_apart : ∀ w ∈ L, ∀ w' ∈ L, ∀ u ∈ L, ∀ u' ∈ L, w ≠ u → w' ≠ u' →
      ∀ n ∈ itemLegs (t.deco.entry w w'), n ∉ itemLegs (t.deco.entry u u') := by
    intro w hw w' hw' u hu' u' hu'' h₁ h₂ n hn hn'
    unfold Deco.entry at hn hn'
    rw [itemLegs_append, itemLegs_map_inl, List.mem_append] at hn hn'
    rcases hn with hn | hn <;> rcases hn' with hn' | hn'
    · exact h₁ (t.S.right.injective (funiq _ (rb w hw) _ (rb u hu') n hn hn'))
    · exact uinv_seg_leg_not_fringe hu (white u' hu'') (mem_itemLegs.mp hn') (rb w hw) hn
    · exact uinv_seg_leg_not_fringe hu (white w' hw') (mem_itemLegs.mp hn) (rb u hu') hn'
    · exact h₂ (t.S.right.injective (uinv_seg_leg_unique hu (white w' hw') (white u' hu'') (mem_itemLegs.mp hn)
        (mem_itemLegs.mp hn')))
  have chain : ∀ (M : List D) (p : D), (∀ x ∈ M, x ∈ L) → p ∈ L → M.Nodup → p ∉ M.dropLast →
      (itemLegs (t.deco.chain p M)).Nodup := by
    intro M
    induction M with
    | nil => intro _ _ _ _ _; exact List.nodup_nil
    | cons w M ih =>
        intro p hM hp hnd hpd
        rw [Deco.chain_cons, itemLegs_append]
        have hw : w ∈ L := hM w List.mem_cons_self
        obtain ⟨hwM, hndM⟩ := List.nodup_cons.mp hnd
        refine List.nodup_append.mpr ⟨ih w (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hw hndM
          (fun h => hwM (List.mem_of_mem_dropLast h)), entry_nd w hw p hp, fun a ha b hb e => ?_⟩
        rw [← e] at hb
        obtain ⟨pr, hpr, hx⟩ := Deco.mem_chain_pairs _ w M (mem_itemLegs.mp ha)
        have h₁ : pr.1 ∈ M := mem_pairsOf_fst hpr
        have h₂ : pr.2 ∈ w :: M.dropLast := mem_pairsOf_snd hpr
        have h₂L : pr.2 ∈ L := by
          rcases List.mem_cons.mp h₂ with h | h
          · rw [h]; exact hw
          · exact hM _ (List.mem_cons_of_mem _ (List.mem_of_mem_dropLast h))
        refine entry_apart pr.1 (hM _ (List.mem_cons_of_mem _ h₁)) pr.2 h₂L w hw p hp (fun e' => hwM (e' ▸ h₁))
          (fun e' => hpd ?_) a (mem_itemLegs.mpr hx) hb
        rw [← e']
        cases M with
        | nil => simp [pairsOf] at hpr
        | cons m M' =>
            rw [List.dropLast_cons_cons]
            exact h₂
  have cnd := uinv_face_nodup hu hL
  by_cases ne : L = []
  · subst ne; simp [Deco.reading, itemLegs]
  have e : t.deco.reading L = t.deco.chain (L.getLast ne) L := by
    simp only [Deco.reading, List.getLast?_eq_some_getLast ne]
  rw [e]
  refine chain L _ (fun x hx => hx) (List.getLast_mem ne) cnd ?_
  have nd := cnd
  rw [← List.dropLast_append_getLast ne] at nd
  exact fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl

end Nodup

/-! ## One ghost of a tree -/

section Vert

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st)
  {pre post : List (VRec D)} {v : VRec D} (hv : st.verts = pre ++ v :: post) (hg : v.tree.hasGhost = true)

include hu hv hg in
/-- **The capping at the first ghost of the trees is the capping by names**, in every face. -/
theorem face_fact_vert {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (R : List ℕ → ℂ)
    (ℓ : ℕ → ℕ) :
    ghostCap Kt.dim v.tree.theGhost.ghostWord v.tree.theGhost.legs (itemLegs (st.deco.reading L)) R
        ((itemLegs ((st.deco.reading L).filter (ghostKeep v.tree.theGhost.legs))).map ℓ) =
      ghostCapV (fun n => Kt.dim (st.ltr n).1) [v.tree.theGhost] (itemLegs (st.deco.reading L))
        (fun ℓ' => R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ := by
  set g := v.tree.theGhost with hgdef
  have hvm := ghost_mem_verts hv
  have hgg : g.isGhost = true := CTree.theGhost_isGhost hg
  have hfr : ∀ w ∈ L, ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ g.legs := fun w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hL hw)
  have free : (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) →
      ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
          ((itemLegs ((st.deco.reading L).filter (ghostKeep g.legs))).map ℓ) =
        ghostCapV (fun n => Kt.dim (st.ltr n).1) [g] (itemLegs (st.deco.reading L))
          (fun ℓ' => R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ := fun hfree => by
    rw [ghostCapV_one_free _ (by simpa [List.any_eq_false] using fun n hn hn' => hfree n hn' hn),
      face_keepF Kt.dim g.ghostWord hfree R (ℓ' := ℓ) fun _ _ => rfl]
  by_cases hne : g.legs = []
  · exact free fun n _ => by simp [hne]
  obtain ⟨e, P, Q, -, hwe, hse, hPQ, hseg⟩ := uinv_ghost_locate hu hv hg
  have split := face_split st hseg (uinv_face_nodup hu hL) (uinv_face_white hu hL) hfr
  by_cases hq : st.S.right e ∈ L
  · obtain ⟨A, B, hrd, hfAB⟩ := split.1 hq
    rw [hse] at hrd
    obtain ⟨hwf, hword, -⟩ := hu.tree_ok v hvm
    have hread := (CTree.nodesRead_iff st.ltr v.tree hwf).mp hword.symm
    obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg (CTree.nodesRead_theGhost hread)
    have hnd := ghost_legs_nodup hu hv hg
    have hfree : ∀ n ∈ itemLegs A ++ itemLegs B ++ (itemLegs P ++ itemLegs Q), n ∉ g.legs := fun n hn => by
      rcases List.mem_append.mp hn with hn | hn
      · exact hfAB n hn
      · exact hPQ n hn
    have hrd' : st.deco.reading L = A ++ (P ++ g.items ++ Q) ++ B := by rw [hrd]
    obtain ⟨hL₁, -, -⟩ := face_shapeF hgg hrd' hfree
    have hreads : g.legs.any (fun n => decide (n ∈ itemLegs (st.deco.reading L))) = true := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.any_eq_true]
      refine ⟨x, hx, ?_⟩
      rw [hL₁]
      rw [CTree.legs_ghost hgg] at hx
      simp only [decide_eq_true_eq, List.mem_append]
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    rw [ghostCapV_one_reads _ hreads]
    exact (face_capF Kt.dim st.ltr hgg hnd h₁ h₂ hne hrd' hfree R ℓ).symm
  · exact free (split.2 hq)

include hu hv hg in
/-- **Removing the first ghost of the trees keeps the cleaned state**, up to similarity. -/
theorem canonU_dropGhost₁ (hgv : ghostVerts st.verts = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post)
    (hgo : ghostOf st.verts = v.tree.theGhost) {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    ((st.dropGhost₁ Kt).canonU Kt).Similar Kt.dim (st.canonU Kt) := by
  set g := v.tree.theGhost with hgdef
  set t' := st.dropGhost₁ Kt with ht'
  have hgl : st.ghostLegs = g.legs := by unfold OState.ghostLegs; rw [hgo]
  have hvt : t'.verts = pre ++ ⟨v.root, v.ds, v.tree.dropGhost⟩ :: post := hgv
  have hdg := CTree.gclean_dropGhost' hg
  -- the ghosts
  have hGL : st.ghostList.Perm (g :: t'.ghostList) := by
    unfold OState.ghostList
    rw [hvt, hv]
    have hb : t'.blacks = st.blacks := rfl
    have hf : t'.fringes = st.fringes := rfl
    rw [hb, hf]
    simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    refine List.Perm.trans ?_ List.perm_middle
    refine List.Perm.append_left _ (List.Perm.append_right _ hdg.2.symm)
  have hmem : ∀ n, n ∈ st.ghostLegsAll ↔ n ∈ g.legs ∨ n ∈ t'.ghostLegsAll := fun n => by
    unfold OState.ghostLegsAll
    rw [(hGL.flatMap_right CTree.legs).mem_iff, List.flatMap_cons, List.mem_append]
  have hnd := uinv_ghostLegs_nodup hu
  have hndG : (st.ghostList.flatMap CTree.legs).Nodup := hnd
  -- the cleaned trees, white corners, fringes and legs agree
  have hverts : (t'.canonU Kt).verts = (st.canonU Kt).verts := by
    show t'.verts.map _ = st.verts.map _
    rw [hvt, hv]
    simp only [List.map_append, List.map_cons, hdg.1]
  have hseg : ∀ d, (t'.canonU Kt).seg d = (st.canonU Kt).seg d := fun d => by
    show ((st.seg d).filter (ghostKeep st.ghostLegs)).filter (ghostKeep t'.ghostLegsAll) =
      (st.seg d).filter (ghostKeep st.ghostLegsAll)
    rw [hgl]
    exact filter_ghostKeep_twice _ hmem
  have hlegs : (t'.canonU Kt).legs = (st.canonU Kt).legs := by
    show (st.legs.filter fun n => !decide (n ∈ st.ghostLegs)).filter (fun n => !decide (n ∈ t'.ghostLegsAll)) =
      st.legs.filter fun n => !decide (n ∈ st.ghostLegsAll)
    rw [hgl]
    exact filter_not_mem_twice _ hmem
  have hdeco : (t'.canonU Kt).deco = (st.canonU Kt).deco := by
    show (⟨st.S.right, st.C.shore, st.cname, (t'.canonU Kt).seg, (t'.canonU Kt).fringes⟩ : Deco D) =
      ⟨st.S.right, st.C.shore, st.cname, (st.canonU Kt).seg, (st.canonU Kt).fringes⟩
    rw [funext hseg]
    rfl
  have hdecoB : t'.canonBase.deco = st.canonBase.deco := hdeco
  have hfr : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, ∀ w ∈ L,
      ∀ n ∈ st.deco.fringeLegs (st.deco.right w), n ∉ g.legs := fun L hL w hw =>
    ghost_not_fringe hu hv hg _ (uinv_right_black hu hL hw)
  have hrd : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      t'.deco.reading L = (st.deco.reading L).filter (ghostKeep g.legs) := fun L hL => by
    rw [OState.dropGhost₁_deco, hgl]
    exact st.deco.dropSeg_reading (hfr L hL)
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  refine ⟨rfl, by rw [hverts], List.Perm.refl _, rfl, rfl, fun d _ => hseg d, rfl, rfl, by rw [hlegs],
    List.Perm.refl _, fun L hL w hw => ?_, fun l _ => ?_, ⟨(st.canonU Kt).whites, List.Perm.refl _, ?_⟩⟩
  · -- the faces are white
    refine uinv_face_white hu (L := L) ?_ w hw
    have e : (t'.canonU Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
      simp only [ht', OState.canonU, OState.dropGhost₁, List.map_map, Function.comp_def]
    rw [e] at hL
    exact hL
  · -- the outer map
    have hpt : t'.pieces = [.face ds₀] := hp
    have hob : t'.canonBase.frame.outerReading = st.canonBase.frame.outerReading := by
      rw [OState.outerReading_face (st := t'.canonBase) hpt, OState.outerReading_face (st := st.canonBase) hp,
        hdecoB]
    show ghostCapMap _ t'.ghostList (itemLegs t'.frame.outerReading) (itemLegs t'.canonBase.frame.outerReading)
        t'.outerMap l =
      ghostCapMap _ st.ghostList (itemLegs st.frame.outerReading) (itemLegs st.canonBase.frame.outerReading)
        st.outerMap l
    unfold ghostCapMap
    rw [hob]
    refine ghostCapV_step _ hGL hndG (fun n => ?_) (fun ℓ' => ?_) _
    · rw [OState.outerReading_face hpt, OState.outerReading_face hp]
      unfold afterMark
      rw [mem_itemLegs_rotate, mem_itemLegs_rotate, hrd ds₀ hds, mem_itemLegs_filter]
    · rw [← outerVal_eq_map Kt t' hpt (fun _ => 0), outerVal_dropGhost hu hv hg hgo hp (fun _ => 0) ℓ',
        st.deco.dropSeg_reading (hfr ds₀ hds), face_fact_vert hu hv hg hds]
      rw [ghostCapV_congr_names _ _ (N' := itemLegs st.frame.outerReading) (fun n => by
        rw [OState.outerReading_face hp]; unfold afterMark; rw [mem_itemLegs_rotate])]
      refine ghostCapV_congr_F _ _ _ (fun ℓ'' => ?_) _
      rw [← outerVal_eq_map Kt st hp (fun _ => 0), outerVal_face hp]
  · -- the inner white maps
    show List.Forall₂ _ ((st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim st.ghostY st.ghostLegs
      (itemLegs (st.deco.reading w.ds)) w.R⟩ : WRec D)).map _) (st.whites.map _)
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun w hw => ⟨rfl, fun l _ => ?_⟩
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hw)
    have hY : st.ghostY = g.ghostWord := by unfold OState.ghostY; rw [hgo]
    show ghostCapMap _ t'.ghostList (itemLegs (t'.deco.reading w.ds)) (itemLegs (t'.canonBase.deco.reading w.ds))
        (ghostCap Kt.dim st.ghostY st.ghostLegs (itemLegs (st.deco.reading w.ds)) w.R) l =
      ghostCapMap _ st.ghostList (itemLegs (st.deco.reading w.ds)) (itemLegs (st.canonBase.deco.reading w.ds)) w.R l
    unfold ghostCapMap
    rw [hdecoB, hY, hgl]
    refine ghostCapV_step _ hGL hndG (fun n => ?_) (fun ℓ' => ?_) _
    · rw [hrd w.ds hL, mem_itemLegs_filter]
    · rw [hrd w.ds hL]
      exact face_fact_vert hu hv hg hL w.R ℓ'

end Vert

/-! ## One ghost of the fringes -/

section Fringe

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ} {st : OState D}
  (hu : UInv Kt letters decs PM st) {e : D} (he : e ∈ st.blacks.flatten)
  (hg : (st.fringes e).any fringeHasGhost = true)

include hu he hg in
/-- **The capping at the first ghost of the fringes is the capping by names**, in every face. -/
theorem face_fact_fringe {L : List D} (hL : L ∈ st.whites.map (·.ds) ++ facePieces st.pieces) (R : List ℕ → ℂ)
    (ℓ : ℕ → ℕ) :
    ghostCap Kt.dim (fringeGhost (st.fringes e)).ghostWord (fringeGhost (st.fringes e)).legs
        (itemLegs (st.deco.reading L)) R
        ((itemLegs ((st.deco.reading L).filter (ghostKeep (fringeGhost (st.fringes e)).legs))).map ℓ) =
      ghostCapV (fun n => Kt.dim (st.ltr n).1) [fringeGhost (st.fringes e)] (itemLegs (st.deco.reading L))
        (fun ℓ' => R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ := by
  set g := fringeGhost (st.fringes e) with hgdef
  have hgg : g.isGhost = true := fringeGhost_isGhost hg
  have free : (∀ n ∈ itemLegs (st.deco.reading L), n ∉ g.legs) →
      ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading L)) R
          ((itemLegs ((st.deco.reading L).filter (ghostKeep g.legs))).map ℓ) =
        ghostCapV (fun n => Kt.dim (st.ltr n).1) [g] (itemLegs (st.deco.reading L))
          (fun ℓ' => R ((itemLegs (st.deco.reading L)).map ℓ')) ℓ := fun hfree => by
    rw [ghostCapV_one_free _ (by simpa [List.any_eq_false] using fun n hn hn' => hfree n hn' hn),
      face_keepF Kt.dim g.ghostWord hfree R (ℓ' := ℓ) fun _ _ => rfl]
  by_cases hne : g.legs = []
  · exact free fun n _ => by simp [hne]
  by_cases hq : st.S.right e ∈ L
  · obtain ⟨A, B, P, Q, hrd, hfree⟩ := fringe_face_block hu he hg L hL hq
    obtain ⟨sh, -, hread⟩ := fringe_ghost_read hu he hg
    obtain ⟨h₁, h₂⟩ := CTree.ghost_letters st.ltr hgg hread
    have hnd := fringe_ghost_nodup hu he hg
    obtain ⟨hL₁, -, -⟩ := face_shapeF hgg hrd hfree
    have hreads : g.legs.any (fun n => decide (n ∈ itemLegs (st.deco.reading L))) = true := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
      rw [List.any_eq_true]
      refine ⟨x, hx, ?_⟩
      rw [hL₁]
      rw [CTree.legs_ghost hgg] at hx
      simp only [decide_eq_true_eq, List.mem_append]
      rcases List.mem_append.mp hx with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
    rw [ghostCapV_one_reads _ hreads]
    exact (face_capF Kt.dim st.ltr hgg hnd h₁ h₂ hne hrd hfree R ℓ).symm
  · exact free (fringe_face_free hu he hg L hL hq)

include hu he hg in
/-- **Removing the first ghost of the fringes keeps the cleaned state**, up to similarity. -/
theorem canonU_dropFringe₁ {ds₀ : List D} (hp : st.pieces = [.face ds₀]) :
    ((st.dropFringe₁ Kt e).canonU Kt).Similar Kt.dim (st.canonU Kt) := by
  set g := fringeGhost (st.fringes e) with hgdef
  set t' := st.dropFringe₁ Kt e with ht'
  have hbnd : st.blacks.flatten.Nodup := by
    have h := hu.records.faceNodup
    simp only [List.flatten_append] at h
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).1
  obtain ⟨A, B, hAB⟩ := List.append_of_mem he
  have hAB' := hbnd
  rw [hAB] at hAB'
  have heA : e ∉ A := fun h => (List.nodup_append.mp hAB').2.2 e h e List.mem_cons_self rfl
  have heB : e ∉ B := fun h => (List.pairwise_cons.mp (List.nodup_append.mp hAB').2.1).1 e h rfl
  have hdrop := fringeClean_drop hg
  -- the ghosts
  have hGL : st.ghostList.Perm (g :: t'.ghostList) := by
    unfold OState.ghostList
    have hv : t'.verts = st.verts := rfl
    have hb : t'.blacks = st.blacks := rfl
    rw [hv, hb, hAB]
    have hf : t'.fringes = Function.update st.fringes e (fringeDrop (st.fringes e)) := rfl
    rw [hf]
    have eA : A.flatMap (fun x => fringeGhosts (Function.update st.fringes e (fringeDrop (st.fringes e)) x)) =
        A.flatMap fun x => fringeGhosts (st.fringes x) :=
      List.flatMap_congr fun x hx => by rw [Function.update_of_ne (by rintro rfl; exact heA hx)]
    have eB : B.flatMap (fun x => fringeGhosts (Function.update st.fringes e (fringeDrop (st.fringes e)) x)) =
        B.flatMap fun x => fringeGhosts (st.fringes x) :=
      List.flatMap_congr fun x hx => by rw [Function.update_of_ne (by rintro rfl; exact heB hx)]
    simp only [List.flatMap_append, List.flatMap_cons, Function.update_self, eA, eB]
    refine List.Perm.trans ?_ List.perm_middle
    refine List.Perm.append_left _ (List.Perm.trans ?_ List.perm_middle)
    exact List.Perm.append_left _ (List.Perm.append_right _ hdrop.2.symm)
  have hmem : ∀ n, n ∈ st.ghostLegsAll ↔ n ∈ g.legs ∨ n ∈ t'.ghostLegsAll := fun n => by
    unfold OState.ghostLegsAll
    rw [(hGL.flatMap_right CTree.legs).mem_iff, List.flatMap_cons, List.mem_append]
  have hndG : (st.ghostList.flatMap CTree.legs).Nodup := uinv_ghostLegs_nodup hu
  have hsegw : ∀ d, st.black d = false → (t'.canonU Kt).seg d = (st.canonU Kt).seg d := fun d hd => by
    show (st.seg d).filter (ghostKeep t'.ghostLegsAll) = (st.seg d).filter (ghostKeep st.ghostLegsAll)
    refine filter_ghostKeep_congr _ fun n hn => ?_
    have hng := fringe_ghost_not_seg hu he hg d hd n (mem_itemLegs'.mpr hn)
    rw [hmem n]
    exact ⟨Or.inr, fun h => h.elim (fun h' => absurd h' hng) id⟩
  have hfr' : (t'.canonU Kt).fringes = (st.canonU Kt).fringes := by
    funext x
    show (if x ∈ st.blacks.flatten then fringeClean (Function.update st.fringes e (fringeDrop (st.fringes e)) x)
        else Function.update st.fringes e (fringeDrop (st.fringes e)) x) =
      if x ∈ st.blacks.flatten then fringeClean (st.fringes x) else st.fringes x
    by_cases hx : x = e
    · subst hx
      rw [if_pos he, if_pos he, Function.update_self, hdrop.1]
    · rw [Function.update_of_ne hx]
  have hlegs : (t'.canonU Kt).legs = (st.canonU Kt).legs := by
    show (st.legs.filter fun n => !decide (n ∈ g.legs)).filter (fun n => !decide (n ∈ t'.ghostLegsAll)) =
      st.legs.filter fun n => !decide (n ∈ st.ghostLegsAll)
    exact filter_not_mem_twice _ hmem
  have hrdC : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      t'.canonBase.deco.reading L = st.canonBase.deco.reading L := fun L hL =>
    Deco.reading_congr_seg t'.canonBase.deco st.canonBase.deco rfl hfr' fun w hw => hsegw _ (by
      show st.black (st.S.right w) = false
      rw [OState.black_right]; exact uinv_face_white hu hL w hw)
  have hrd : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces,
      t'.deco.reading L = (st.deco.reading L).filter (ghostKeep g.legs) := fun L hL =>
    dropFringe₁_reading hu he hg hL
  have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hverts : (t'.canonU Kt).verts = (st.canonU Kt).verts := rfl
  refine ⟨rfl, by rw [hverts], List.Perm.refl _, rfl, rfl, fun d hd => hsegw d hd, hfr', rfl, by rw [hlegs],
    List.Perm.refl _, fun L hL w hw => ?_, fun l _ => ?_, ⟨(st.canonU Kt).whites, List.Perm.refl _, ?_⟩⟩
  · refine uinv_face_white hu (L := L) ?_ w hw
    have e' : (t'.canonU Kt).whites.map (·.ds) = st.whites.map (·.ds) := by
      simp only [ht', OState.canonU, OState.dropFringe₁, List.map_map, Function.comp_def]
    rw [e'] at hL
    exact hL
  · have hpt : t'.pieces = [.face ds₀] := hp
    have hob : t'.canonBase.frame.outerReading = st.canonBase.frame.outerReading := by
      rw [OState.outerReading_face (st := t'.canonBase) hpt, OState.outerReading_face (st := st.canonBase) hp,
        hrdC ds₀ hds]
    show ghostCapMap _ t'.ghostList (itemLegs t'.frame.outerReading) (itemLegs t'.canonBase.frame.outerReading)
        t'.outerMap l =
      ghostCapMap _ st.ghostList (itemLegs st.frame.outerReading) (itemLegs st.canonBase.frame.outerReading)
        st.outerMap l
    unfold ghostCapMap
    rw [hob]
    refine ghostCapV_step _ hGL hndG (fun n => ?_) (fun ℓ' => ?_) _
    · rw [OState.outerReading_face hpt, OState.outerReading_face hp]
      unfold afterMark
      rw [mem_itemLegs_rotate, mem_itemLegs_rotate, hrd ds₀ hds, mem_itemLegs_filter]
    · rw [← outerVal_eq_map Kt t' hpt (fun _ => 0), outerVal_face hpt]
      have hom : t'.outerMap = st.ghostOuterAt Kt g.legs g.ghostWord := rfl
      rw [hom]
      unfold OState.ghostOuterAt
      rw [hp]
      simp only
      rw [hrd ds₀ hds, rotMap_rotMap_cancel _ (legShift_le _ _), face_fact_fringe hu he hg hds]
      rw [ghostCapV_congr_names _ _ (N' := itemLegs st.frame.outerReading) (fun n => by
        rw [OState.outerReading_face hp]; unfold afterMark; rw [mem_itemLegs_rotate])]
      refine ghostCapV_congr_F _ _ _ (fun ℓ'' => ?_) _
      rw [← outerVal_eq_map Kt st hp (fun _ => 0), outerVal_face hp]
  · show List.Forall₂ _ ((st.whites.map fun w => (⟨w.ds, ghostCap Kt.dim g.ghostWord g.legs
      (itemLegs (st.deco.reading w.ds)) w.R⟩ : WRec D)).map _) (st.whites.map _)
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun w hw => ⟨rfl, fun l _ => ?_⟩
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hw)
    show ghostCapMap _ t'.ghostList (itemLegs (t'.deco.reading w.ds)) (itemLegs (t'.canonBase.deco.reading w.ds))
        (ghostCap Kt.dim g.ghostWord g.legs (itemLegs (st.deco.reading w.ds)) w.R) l =
      ghostCapMap _ st.ghostList (itemLegs (st.deco.reading w.ds)) (itemLegs (st.canonBase.deco.reading w.ds)) w.R l
    unfold ghostCapMap
    rw [hrdC w.ds hL]
    refine ghostCapV_step _ hGL hndG (fun n => ?_) (fun ℓ' => ?_) _
    · rw [hrd w.ds hL, mem_itemLegs_filter]
    · rw [hrd w.ds hL]
      exact face_fact_fringe hu he hg hL w.R ℓ'

end Fringe

end SymPlGH.Decision.Even.Open
