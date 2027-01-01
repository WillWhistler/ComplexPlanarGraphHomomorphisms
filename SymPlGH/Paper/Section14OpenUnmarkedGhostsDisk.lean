module

public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# The disk of a cleared white bigon after the cleaning

For the unshaded bigon (Theorem 14.10) on the unmarked state: the cleared state of the lift, stripped of the marks
and of every ghost (`(c.strip).dropGhosts Kt`), keeps the disk `[φ d, d]` with its map, as the only white face holding
`d`, inner, reading the first sides of the two stacks of its deleted corners, which are distinct legs; and the letters
are kept (`wbClean_disk`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

variable {D : Type} [Fintype D] [DecidableEq D]

theorem stackOn_leaf_isGhost : ∀ (ps : StripStack) (k : ℕ), (stackOn ps (.leaf k)).isGhost = false
  | [], _ => rfl
  | _ :: ps, k => stackOn_leaf_isGhost ps k

theorem stackOn_leaf_hasGhost : ∀ (ps : StripStack) (k : ℕ), (stackOn ps (.leaf k)).hasGhost = false
  | [], _ => rfl
  | _ :: ps, k => stackOn_leaf_hasGhost ps k

theorem stackFirst_sublist : ∀ (ps : StripStack) (t : CTree), (stackFirst ps).Sublist (stackOn ps t).legs
  | [], _ => List.nil_sublist _
  | x :: ps, t => by
      show (x.2.1 ++ stackFirst ps).Sublist (x.2.1 ++ ((stackOn ps t).legs ++ x.2.2))
      exact ((stackFirst_sublist ps t).trans (List.sublist_append_left _ _)).append_left _

/-- A record whose root COPY vertex has a first child without ghosts keeps that child when a ghost is removed. -/
theorem ghostVerts_keep {ch : CTree} (hc₁ : ch.isGhost = false) (hc₂ : ch.hasGhost = false) {r : D}
    {ds : List D} : ∀ {vs : List (VRec D)} {rest : CForest}, (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ vs →
      ∃ rest', (⟨r, ds, .copy (.cons ch rest')⟩ : VRec D) ∈ ghostVerts vs
  | [], _, h => by simp at h
  | v :: vs, rest, h => by
      by_cases hv : v.tree.hasGhost = true
      · rcases List.mem_cons.mp h with h | h
        · subst h
          refine ⟨rest.dropGhost, ?_⟩
          simp only [ghostVerts, hv, ↓reduceIte]
          refine List.mem_cons.mpr (Or.inl ?_)
          simp [CTree.dropGhost, CForest.dropGhost, hc₁, hc₂]
        · exact ⟨rest, by simp only [ghostVerts, hv, ↓reduceIte]; exact List.mem_cons_of_mem _ h⟩
      · rcases List.mem_cons.mp h with h | h
        · subst h
          exact ⟨rest, by simp only [ghostVerts, hv, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_self⟩
        · obtain ⟨rest', h'⟩ := ghostVerts_keep hc₁ hc₂ h
          exact ⟨rest', by simp only [ghostVerts, hv, Bool.false_eq_true, ↓reduceIte]; exact List.mem_cons_of_mem _ h'⟩

/-- The legs of the first child of a root COPY vertex holding a ghost are not legs of that ghost. -/
theorem ghost_not_first {ch : CTree} {rest : CForest} (hc₁ : ch.isGhost = false) (hc₂ : ch.hasGhost = false)
    (hg : (CTree.copy (.cons ch rest)).hasGhost = true) (hnd : (CTree.copy (.cons ch rest)).legs.Nodup) :
    ∀ n ∈ ch.legs, n ∉ (CTree.copy (.cons ch rest)).theGhost.legs := by
  intro n hn hng
  have e : (CTree.copy (.cons ch rest)).theGhost = rest.theGhost := by
    simp [CTree.theGhost, CForest.theGhost, hc₁, hc₂]
  have hr : rest.hasGhost = true := by
    have h' : (CForest.cons ch rest).hasGhost = true := hg
    rcases CForest.hasGhost_cons.mp h' with h | h | h
    · rw [hc₁] at h; exact absurd h (by decide)
    · rw [hc₂] at h; exact absurd h (by decide)
    · exact h
  rw [e] at hng
  obtain ⟨X, Z, e₁, -⟩ := CForest.legs_dropGhost hr
  have hnr : n ∈ rest.legs := by rw [e₁]; exact List.mem_append_left _ (List.mem_append_right _ hng)
  have hnd' : (ch.legs ++ rest.legs).Nodup := hnd
  exact (List.nodup_append.mp hnd').2.2 n hn n hnr rfl

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The disk kept by the removal of the ghosts**: with the invariant and one face piece, the disk `[e, d]` with map
`R` reading the legs `Λ`, the only white face holding `d`, the legs `Λ` on the first children of the root COPY
vertices of two records. -/
structure DiskOK (Kt : OpenKit) (letters : List ℕ) (decs : Bool → List ℕ) (PM : PlaneMaps Kt.dim ℂ)
    (s : OState D) (e d : D) (R : List ℕ → ℂ) (Λ : List ℕ) (rx ry : D) (dsx dsy : List D) (chx chy : CTree) :
    Prop where
  inv : UInv Kt letters decs PM s
  face : ∃ ds₀, s.pieces = [.face ds₀]
  disk : (⟨[e, d], R⟩ : WRec D) ∈ s.whites
  only : ∀ w ∈ s.whites, d ∈ w.ds → w = ⟨[e, d], R⟩
  reading : s.deco.reading [e, d] = Λ.map Sum.inl
  recx : ∃ rest, (⟨rx, dsx, .copy (.cons chx rest)⟩ : VRec D) ∈ s.verts
  recy : ∃ rest, (⟨ry, dsy, .copy (.cons chy rest)⟩ : VRec D) ∈ s.verts
  chx₁ : chx.isGhost = false
  chx₂ : chx.hasGhost = false
  chy₁ : chy.isGhost = false
  chy₂ : chy.hasGhost = false
  sub : ∀ n ∈ Λ, n ∈ chx.legs ∨ n ∈ chy.legs

/-- The legs of a first child of a root COPY vertex are no legs of the first ghost of the state. -/
theorem first_not_ghost {s : OState D} (hu : UInv Kt letters decs PM s) {r : D} {ds : List D} {ch : CTree}
    {rest : CForest} (hc₁ : ch.isGhost = false) (hc₂ : ch.hasGhost = false)
    (hm : (⟨r, ds, .copy (.cons ch rest)⟩ : VRec D) ∈ s.verts) {pre post : List (VRec D)} {v : VRec D}
    (hv : s.verts = pre ++ v :: post) (hg : v.tree.hasGhost = true) :
    ∀ n ∈ ch.legs, n ∉ v.tree.theGhost.legs := by
  intro n hn hng
  have hnt : n ∈ (CTree.copy (.cons ch rest)).legs := List.mem_append_left _ hn
  rw [hv] at hm
  rcases List.mem_append.mp hm with h | h
  · exact ghost_not_other hu hv hg _ (List.mem_append_left _ h) n hnt hng
  · rcases List.mem_cons.mp h with h | h
    · subst h
      have hnd : (CTree.copy (.cons ch rest)).legs.Nodup := by
        have h₁ := (uinv_legs_split hu).1
        rw [hv, List.flatMap_append, List.flatMap_cons] at h₁
        exact (List.nodup_append.mp (List.nodup_append.mp h₁).2.1).1
      exact ghost_not_first hc₁ hc₂ hg hnd n hn hng
    · exact ghost_not_other hu hv hg _ (List.mem_append_right _ h) n hnt hng

/-- **One removal of a ghost keeps the disk.** -/
theorem DiskOK.dropGhost (laws : KitLaws Kt letters decs) {s : OState D} {e d : D} {R : List ℕ → ℂ}
    {Λ : List ℕ} {rx ry : D} {dsx dsy : List D} {chx chy : CTree}
    (h : DiskOK Kt letters decs PM s e d R Λ rx ry dsx dsy chx chy) :
    DiskOK Kt letters decs PM (s.dropGhost Kt) e d R Λ rx ry dsx dsy chx chy := by
  obtain ⟨ds₀, hp⟩ := h.face
  have hu := h.inv
  have hdisk : [e, d] ∈ s.whites.map (·.ds) ++ facePieces s.pieces :=
    List.mem_append_left _ (List.mem_map_of_mem (f := fun w : WRec D => w.ds) h.disk)
  -- the common part: a removal capping at legs `gl` free on the disk
  have common : ∀ (gl : List ℕ) (Y : Word) (s' : OState D), (∀ n ∈ Λ, n ∉ gl) →
      UInv Kt letters decs PM s' → s'.pieces = s.pieces →
      s'.whites = s.whites.map (fun w => ⟨w.ds, ghostCap Kt.dim Y gl (itemLegs (s.deco.reading w.ds)) w.R⟩) →
      s'.deco.reading [e, d] = (s.deco.reading [e, d]).filter (ghostKeep gl) →
      (∃ rest, (⟨rx, dsx, .copy (.cons chx rest)⟩ : VRec D) ∈ s'.verts) →
      (∃ rest, (⟨ry, dsy, .copy (.cons chy rest)⟩ : VRec D) ∈ s'.verts) →
      DiskOK Kt letters decs PM s' e d R Λ rx ry dsx dsy chx chy := by
    intro gl Y s' hfree hu' hp' hw' hrd' hx' hy'
    have hcap : ghostCap Kt.dim Y gl (itemLegs (s.deco.reading [e, d])) R = R := by
      rw [h.reading, itemLegs_map_inl]
      exact ghostCap_of_free _ _ hfree R
    refine ⟨hu', ⟨ds₀, hp'.trans hp⟩, ?_, ?_, ?_, hx', hy', h.chx₁, h.chx₂, h.chy₁, h.chy₂, h.sub⟩
    · rw [hw']
      have := List.mem_map_of_mem (f := fun w : WRec D => (⟨w.ds, ghostCap Kt.dim Y gl
        (itemLegs (s.deco.reading w.ds)) w.R⟩ : WRec D)) h.disk
      simp only at this
      rw [hcap] at this
      exact this
    · intro w hw hdw
      rw [hw'] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      have e₀ := h.only w₀ hw₀ hdw
      subst e₀
      simp only [hcap]
    · rw [hrd', h.reading]
      exact ghostKeep_map_inl hfree
  unfold OState.dropGhost
  split
  · rename_i hany
    obtain ⟨pre, post, v, hv, hg, hgv, hgo⟩ := ghostVerts_split (List.any_eq_true.mp hany)
    have hgl : s.ghostLegs = v.tree.theGhost.legs := by unfold OState.ghostLegs; rw [hgo]
    have hfree : ∀ n ∈ Λ, n ∉ s.ghostLegs := by
      intro n hn
      rw [hgl]
      obtain ⟨restx, hx⟩ := h.recx
      obtain ⟨resty, hy⟩ := h.recy
      rcases h.sub n hn with hn' | hn'
      · exact first_not_ghost hu h.chx₁ h.chx₂ hx hv hg n hn'
      · exact first_not_ghost hu h.chy₁ h.chy₂ hy hv hg n hn'
    refine common s.ghostLegs s.ghostY _ hfree (uinv_dropGhost₁ hu hv hg hgv hgo hp) rfl rfl ?_ ?_ ?_
    · show (s.deco.dropSeg s.ghostLegs).reading [e, d] = _
      refine s.deco.dropSeg_reading fun w hw => ?_
      rw [hgl]
      exact ghost_not_fringe hu hv hg _ (uinv_right_black hu hdisk hw)
    · obtain ⟨restx, hx⟩ := h.recx
      exact ghostVerts_keep h.chx₁ h.chx₂ hx
    · obtain ⟨resty, hy⟩ := h.recy
      exact ghostVerts_keep h.chy₁ h.chy₂ hy
  · cases hge : s.ghostEdge with
    | none => exact h
    | some e₀ =>
        obtain ⟨he, hg⟩ := ghostEdge_some hge
        have hfree : ∀ n ∈ Λ, n ∉ (fringeGhost (s.fringes e₀)).legs := by
          intro n hn
          obtain ⟨restx, hx⟩ := h.recx
          obtain ⟨resty, hy⟩ := h.recy
          rcases h.sub n hn with hn' | hn'
          · exact fringe_ghost_not_tree hu he hg _ hx n (List.mem_append_left _ hn')
          · exact fringe_ghost_not_tree hu he hg _ hy n (List.mem_append_left _ hn')
        exact common _ _ _ hfree (uinv_dropFringe₁ hu hp he hg) rfl rfl (dropFringe₁_reading hu he hg hdisk)
          h.recx h.recy

theorem DiskOK.dropGhosts (laws : KitLaws Kt letters decs) {s : OState D} {e d : D} {R : List ℕ → ℂ}
    {Λ : List ℕ} {rx ry : D} {dsx dsy : List D} {chx chy : CTree}
    (h : DiskOK Kt letters decs PM s e d R Λ rx ry dsx dsy chx chy) :
    DiskOK Kt letters decs PM (s.dropGhosts Kt) e d R Λ rx ry dsx dsy chx chy := by
  unfold OState.dropGhosts
  induction ghostSize s generalizing s with
  | zero => exact h
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih (h.dropGhost laws)

section Clean

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : PlaneMaps Kt.dim ℂ}

/-- **The disk of a marked state, stripped**: the strip of a marked state with one face piece holding the disk
`[e, d]` reading the first sides of the stacks on the leaves of two black corners at the first children of two root
COPY vertices. -/
theorem diskOK_strip {c' : OState D} (hc : OpenInv Kt letters decs PM c') {dsc : List D}
    (hp : c'.pieces = [.face dsc]) {e d : D} {R : List ℕ → ℂ} (hw : (⟨[e, d], R⟩ : WRec D) ∈ c'.whites)
    {psx psy : StripStack} {rx ry kx ky : D} {dsx dsy : List D} {restx resty : List CTree}
    (hkx : c'.black kx = true) (hky : c'.black ky = true)
    (hx : (⟨rx, dsx, .copy (CForest.ofList (stackOn psx (.leaf (c'.cname kx)) :: restx))⟩ : VRec D) ∈ c'.verts)
    (hy : (⟨ry, dsy, .copy (CForest.ofList (stackOn psy (.leaf (c'.cname ky)) :: resty))⟩ : VRec D) ∈ c'.verts)
    (hread : c'.deco.reading [e, d] = (stackFirst psx ++ stackFirst psy).map Sum.inl) :
    DiskOK Kt letters decs PM c'.strip e d R (stackFirst psx ++ stackFirst psy) rx ry dsx dsy
      (stackOn psx (.leaf (c'.cname kx))) (stackOn psy (.leaf (c'.cname ky))) := by
  have hmk : ∀ (ps : StripStack) (x : D), c'.black x = true →
      (stackOn ps (.leaf (c'.cname x))).stripMarks = stackOn ps (.leaf (c'.cname x)) := fun ps x hx => by
    obtain ⟨m₁, m₂⟩ := hc.inv.cname_mark x hx
    refine CTree.stripMarks_of_not ?_ ?_ <;> rw [leaves_stackOn] <;> simp [CTree.leaves] <;> tauto
  have hrecs : ∀ {r : D} {dsr : List D} {ch : CTree} {rest : List CTree}, ch.stripMarks = ch →
      (⟨r, dsr, .copy (CForest.ofList (ch :: rest))⟩ : VRec D) ∈ c'.verts →
      ∃ rest', (⟨r, dsr, .copy (.cons ch rest')⟩ : VRec D) ∈ c'.strip.verts := by
    intro r dsr ch rest hch hm
    refine ⟨((CForest.ofList rest).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil), ?_⟩
    have := List.mem_map_of_mem (f := fun v : VRec D => (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)) hm
    have e : CTree.stripMarks (.copy (CForest.ofList (ch :: rest))) =
        .copy (.cons ch (((CForest.ofList rest).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil))) := by
      unfold CTree.stripMarks at hch ⊢
      simp only [CForest.ofList, CTree.substAt, CForest.substAt]
      rw [hch]
    rw [e] at this
    exact this
  refine ⟨OState.uinv_strip hc.inv hc.supply hp, ⟨dsc, hp⟩, hw, fun w hw' hdw => ?_, ?_,
    hrecs (hmk _ kx hkx) hx, hrecs (hmk _ ky hky) hy, stackOn_leaf_isGhost _ _, stackOn_leaf_hasGhost _ _,
    stackOn_leaf_isGhost _ _, stackOn_leaf_hasGhost _ _, fun n hn => ?_⟩
  · exact hc.inv.white_eq_of_mem hw' hw hdw (by simp)
  · show c'.deco.stripSeg.reading _ = _
    rw [Deco.stripSeg_reading, hread, filter_notMark_map_inl]
  · rcases List.mem_append.mp hn with hn | hn
    · exact Or.inl ((stackFirst_sublist _ _).subset hn)
    · exact Or.inr ((stackFirst_sublist _ _).subset hn)

/-- The legs read by the disk are distinct, the two records being distinct. -/
theorem DiskOK.nodup {s : OState D} {e d : D} {R : List ℕ → ℂ} {psx psy : StripStack} {rx ry : D}
    {dsx dsy : List D} {tx ty : CTree}
    (h : DiskOK Kt letters decs PM s e d R (stackFirst psx ++ stackFirst psy) rx ry dsx dsy
      (stackOn psx tx) (stackOn psy ty)) (hne : rx ≠ ry) :
    (stackFirst psx ++ stackFirst psy).Nodup := by
  obtain ⟨restx, hx⟩ := h.recx
  obtain ⟨resty, hy⟩ := h.recy
  have hnd := (uinv_legs_split h.inv).1
  have hpw := (List.nodup_flatMap.mp hnd).2
  have hne' : (⟨rx, dsx, .copy (.cons (stackOn psx tx) restx)⟩ : VRec D) ≠
      ⟨ry, dsy, .copy (.cons (stackOn psy ty) resty)⟩ := fun e => hne (congrArg VRec.root e)
  have : Std.Symm (fun x y : VRec D => List.Disjoint x.tree.legs y.tree.legs) := ⟨fun _ _ h => List.Disjoint.symm h⟩
  have hdj : List.Disjoint (CTree.copy (.cons (stackOn psx tx) restx)).legs
      (CTree.copy (.cons (stackOn psy ty) resty)).legs := hpw.forall hx hy hne'
  have hnx : (CTree.copy (.cons (stackOn psx tx) restx)).legs.Nodup := (List.nodup_flatMap.mp hnd).1 _ hx
  have hny : (CTree.copy (.cons (stackOn psy ty) resty)).legs.Nodup := (List.nodup_flatMap.mp hnd).1 _ hy
  have sx : (stackFirst psx).Sublist (CTree.copy (.cons (stackOn psx tx) restx)).legs :=
    (stackFirst_sublist _ _).trans (List.sublist_append_left _ _)
  have sy : (stackFirst psy).Sublist (CTree.copy (.cons (stackOn psy ty) resty)).legs :=
    (stackFirst_sublist _ _).trans (List.sublist_append_left _ _)
  refine List.nodup_append.mpr ⟨sx.nodup hnx, sy.nodup hny, fun a ha b hb hab => ?_⟩
  subst hab
  exact hdj (sx.subset ha) (sy.subset hb)

/-- **The disk of the cleaned cleared state** (Theorem 14.10): for a white bigon of the lift at a spot of the outer
face, the cleared state stripped of the marks and of every ghost holds the disk `[φ d, d]` with its map `wbClearR`
as the only white face holding `d`; `d` is not on the outer face; the disk reads the first sides of the two stacks
`wbPsX`, `wbPsY`, which are distinct legs; and the letters are those of the cleared state. -/
theorem wbClean_disk (laws : KitLaws Kt letters decs) {st : OState D} {ds : List D} {c d : D}
    (hu : UInv Kt letters decs PM st) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (h : WBAt (st.liftAt c) d) :
    ((⟨[facePerm (st.liftAt c).S d, d], (st.liftAt c).wbClearR Kt d⟩ : WRec D) ∈
        (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).whites ∧
      ∀ w ∈ (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).whites, d ∈ w.ds →
        w = ⟨[facePerm (st.liftAt c).S d, d], (st.liftAt c).wbClearR Kt d⟩) ∧
    ¬ (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).OuterP d ∧
    (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).deco.reading [facePerm (st.liftAt c).S d, d] =
      (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).map Sum.inl ∧
    (stackFirst ((st.liftAt c).wbPsX Kt d) ++ stackFirst ((st.liftAt c).wbPsY Kt d)).Nodup ∧
    (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).ltr = ((st.liftAt c).wbClear Kt d).ltr := by
  have hL : OpenInv Kt letters decs PM (st.liftAt c) := OState.openInv_liftAt hu hp spot
  obtain ⟨hc, -, basec, -, cnamec, hwc, hxc, hyc, fr₁, fr₂⟩ := h.wbClear_spec laws hL
  rw [OState.wbDsX] at hxc
  rw [OState.wbDsY] at hyc
  have hS : ((st.liftAt c).wbClear Kt d).S = (st.liftAt c).S := OState.S_of_base basec
  rw [← hS, ← cnamec] at hxc hyc
  rw [← hS] at hwc fr₁ fr₂
  have hcw : WBAt ((st.liftAt c).wbClear Kt d) d := h.of_base basec hc.inv ⟨_, hwc, by simp⟩
  obtain ⟨-, -, hread⟩ := hcw.clear_reading hc.inv hwc hxc hyc fr₁ fr₂
  obtain ⟨dsc, hdsc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have hkz : ((st.liftAt c).wbClear Kt d).black _ = true := (OState.black_of_base basec).symm ▸ h.black_kz
  have hkb : ((st.liftAt c).wbClear Kt d).black _ = true := (OState.black_of_base basec).symm ▸ h.black_kb
  have hds := diskOK_strip hc hdsc hwc hkz hkb hxc hyc hread
  have hdg := hds.dropGhosts laws
  refine ⟨⟨hdg.disk, hdg.only⟩, ?_, hdg.reading, hds.nodup h.phi_ne.symm, (dropGhosts_kept Kt _).2.2.2.2.2⟩
  have hpieces := (dropGhosts_kept Kt ((st.liftAt c).wbClear Kt d).strip).2.2.1
  have hno : ¬ ((st.liftAt c).wbClear Kt d).OuterP d := hc.inv.not_outer_of_white hwc (by simp)
  intro ho
  exact hno (show OuterListed (facePieces ((st.liftAt c).wbClear Kt d).pieces) d from by
    have : OuterListed (facePieces (((st.liftAt c).wbClear Kt d).strip.dropGhosts Kt).pieces) d := ho
    rwa [hpieces] at this)

end Clean

end SymPlGH.Decision.Even.Open
