module

public import SymPlGH.Paper.Section14RecordCleanLeglessDenotes
public import SymPlGH.Paper.Section14OpenUnmarkedLiftAlike
public import SymPlGH.Paper.Section14OpenUnmarkedCleanIter
public import SymPlGH.Paper.Section14RecordMoveWBTermVacDiskCap
public import SymPlGH.Paper.Section14RecordMoveM2Lift
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# A record of a clean unmarked state describes the canonical cleaned state of its lift (proof of Lemma 14.23)

Let the record `r` describe the clean unmarked state `st`, and let `c` be a white corner of its outer face. The lift
`st.liftAt c` puts two marks beside a corner leaf of the tree of the vertex of `c`; stripping them leaves two empty
copies (ghosts without legs), which the canonical cleaning removes. The record describes the canonical cleaned state
of the lift with the same naming and enumeration (`denotesE_canon_liftAt`): the trees of the canonical state clean
like the old ones, the ghosts removed have no legs, and the maps are capped at no ghost.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The trees -/

section Trees

variable (k : ℕ)

/-- The leaf `k` with two empty copies beside it. -/
abbrev stubLeaf : CTree := .copy (.cons (.leaf k) (.cons (.copy .nil) (.cons (.copy .nil) .nil)))

mutual
/-- **The leaf of a tree without ghosts, with two empty copies put beside it**: its ghosts removed it is the tree with
a singleton copy at the leaf, the ghosts removed have no legs, and it is a ghost as the old tree is. -/
theorem CTree.stub_gclean : ∀ t : CTree, t.hasGhost = false →
    (t.substAt k (stubLeaf k)).gclean = t.substAt k (.copy (.cons (.leaf k) .nil)) ∧
      (t.substAt k (stubLeaf k)).ghosts.flatMap CTree.legs = [] ∧
      (t.substAt k (.copy (.cons (.leaf k) .nil))).isGhost = t.isGhost
  | .copy cs, h => by
    obtain ⟨h1, h2⟩ := CForest.stub_gclean cs (by simpa [CTree.hasGhost] using h)
    refine ⟨by simp only [CTree.substAt, CTree.gclean, h1], by simpa [CTree.substAt, CTree.ghosts] using h2, ?_⟩
    cases cs <;> rfl
  | .strip W a b c, h => by
    obtain ⟨h1, h2, h3⟩ := CTree.stub_gclean c (by simpa [CTree.hasGhost] using h)
    refine ⟨by simp only [CTree.substAt, CTree.gclean, h1], by simpa [CTree.substAt, CTree.ghosts] using h2, ?_⟩
    simpa [CTree.substAt, CTree.isGhost] using h3
  | .decoder _ _, _ => by simp [CTree.substAt, CTree.gclean, CTree.ghosts, CTree.isGhost]
  | .leaf j, _ => by
    by_cases hj : j = k
    · subst hj
      simp [CTree.substAt, CTree.gclean, CForest.gclean, CTree.ghosts, CForest.ghosts, CTree.isGhost, CTree.legs, CForest.legs]
    · simp [CTree.substAt, hj, CTree.gclean, CTree.ghosts, CTree.isGhost]

theorem CForest.stub_gclean : ∀ cs : CForest, cs.hasGhost = false →
    (cs.substAt k (stubLeaf k)).gclean = cs.substAt k (.copy (.cons (.leaf k) .nil)) ∧
      (cs.substAt k (stubLeaf k)).ghosts.flatMap CTree.legs = []
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons t rest, h => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h
    obtain ⟨⟨hg, hh⟩, hr⟩ := h
    obtain ⟨t1, t2, t3⟩ := CTree.stub_gclean t hh
    obtain ⟨r1, r2⟩ := CForest.stub_gclean rest hr
    have hng : (t.substAt k (stubLeaf k)).gclean.isGhost = false := by rw [t1, t3, hg]
    refine ⟨?_, ?_⟩
    · simp only [CForest.substAt, CForest.gclean, t1, t3, hg, r1, Bool.false_eq_true, ite_false]
    · simp only [CForest.substAt, CForest.ghosts, hng, List.flatMap_append, t2, r2, Bool.false_eq_true, ite_false,
        List.nil_append, List.flatMap_nil]
end

theorem clean_singleton_leaf : (CTree.copy (.cons (.leaf k) .nil)).clean = (CTree.leaf k).clean := rfl

end Trees

section Lifted

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- **The tree of a lifted record, the marks stripped**: its ghosts removed it cleans like the old tree, and the
ghosts removed have no legs. -/
theorem lifted_strip_tree_facts (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c : D}
    (hcw : st.black c = false) {v : VRec D} (hv : v ∈ st.verts) :
    (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).tree.stripMarks.gclean.clean =
        v.tree.clean ∧
      (if c ∈ v.ds then (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).tree.stripMarks.ghosts.flatMap
        CTree.legs = [] := by
  have n₁ : markOne ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inr rfl) rfl
  have hbl : st.black (st.S.left c) = true := by
    have h₁ := st.C.colour_at_next_vertex (st.S.left c)
    unfold OState.black at hcw ⊢
    rw [h₁, hcw]; rfl
  obtain ⟨hk₁, hk₂⟩ := hu.cname_mark (st.S.left c) hbl
  have hng := hc.1.1 v hv
  have hgs := hc.2 v hv
  obtain ⟨g₁, g₂⟩ := CTree.gclean_of_noGhost hng
  split
  · show (st.liftTree v c).stripMarks.gclean.clean = v.tree.clean ∧
      (st.liftTree v c).stripMarks.ghosts.flatMap CTree.legs = []
    unfold OState.liftTree CTree.stripMarks
    split_ifs
    · simp only [CTree.substAt, ite_true, show markTwo ≠ markOne from markOne_ne_markTwo'.symm, ite_false,
        CTree.substAt_of_not_mem _ _ v.tree n₁, CTree.substAt_of_not_mem _ _ v.tree n₂]
      simp only [CForest.substAt, CTree.substAt, ite_true, show markTwo ≠ markOne from markOne_ne_markTwo'.symm,
        show markOne ≠ markTwo from markOne_ne_markTwo', ite_false, CTree.substAt_of_not_mem _ _ v.tree n₁,
        CTree.substAt_of_not_mem _ _ v.tree n₂]
      by_cases hgt : v.tree.isGhost = true
      · have e := CTree.eq_nil_of_isGhost hgs hgt
        rw [e]
        simp [CTree.gclean, CForest.gclean, CTree.isGhost, CTree.ghosts, CForest.ghosts, CTree.clean, CForest.clean,
          CForest.collapse, CTree.legs, CForest.legs]
      · have hgt' : v.tree.isGhost = false := by simpa using hgt
        refine ⟨?_, ?_⟩
        · simp only [CTree.gclean, CForest.gclean, g₁, hgt', CTree.isGhost, ite_true, Bool.false_eq_true,
            ite_false]
          show (CForest.clean (.cons v.tree .nil)).collapse = v.tree.clean
          simp only [CForest.clean]
          split_ifs with h
          · rw [CTree.eq_of_isEmptyCopy h]; rfl
          · rfl
        · simp [CTree.ghosts, CForest.ghosts, CTree.gclean, CForest.gclean, CTree.isGhost, g₁, g₂, hgt',
            CTree.legs, CForest.legs]
    · rw [CTree.substAt_substAt _ _ _ _ hk₁.symm v.tree n₁, CTree.substAt_substAt _ _ _ _ hk₂.symm v.tree n₂]
      have hS : (((CTree.copy (.cons (.leaf (st.cname (st.S.left c))) (.cons (.leaf markOne)
          (.cons (.leaf markTwo) .nil)))).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)) =
          stubLeaf (st.cname (st.S.left c)) := by
        simp only [CTree.substAt, CForest.substAt, hk₁, hk₂, ite_false, ite_true,
          show markTwo ≠ markOne from markOne_ne_markTwo'.symm, show markOne ≠ markTwo from markOne_ne_markTwo']
      rw [hS]
      obtain ⟨h1, h2, -⟩ := CTree.stub_gclean (st.cname (st.S.left c)) v.tree hng
      refine ⟨?_, h2⟩
      rw [h1, CTree.clean_substAt_congr _ (S' := .leaf (st.cname (st.S.left c)))
        (clean_singleton_leaf _) v.tree, CTree.substAt_leaf_self]
  · rw [CTree.stripMarks_of_not n₁ n₂, g₁, g₂]
    exact ⟨rfl, rfl⟩

end Lifted

/-! ## The canonical cleaned state of the lift -/

section Bridge

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
  {D : Type} [Fintype D] [DecidableEq D] {st : OState D} {ds : List D} {c : D}

/-- The ghosts of the lift with the marks stripped have no legs. -/
theorem lift_strip_ghostLegsAll (hu : UInv Kt letters decs PM st) (hc : st.Clean) (hcw : st.black c = false) :
    (st.liftAt c).strip.ghostLegsAll = [] := by
  unfold OState.ghostLegsAll OState.ghostList
  rw [List.flatMap_append, List.append_eq_nil_iff]
  refine ⟨?_, ?_⟩
  · rw [List.flatMap_eq_nil_iff]
    intro g hg
    obtain ⟨w, hw, hgw⟩ := List.mem_flatMap.mp hg
    obtain ⟨w₁, hw₁, rfl⟩ := List.mem_map.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw₁
    have := (lifted_strip_tree_facts hu hc hcw hv).2
    rw [List.flatMap_eq_nil_iff] at this
    exact this g hgw
  · rw [List.flatMap_eq_nil_iff]
    intro g hg
    obtain ⟨e, he, hge⟩ := List.mem_flatMap.mp hg
    have : fringeGhosts ((st.liftAt c).strip.fringes e) = [] := (fringeClean_of_none (hc.1.2 e he)).2
    rw [this] at hge
    simp at hge

/-- **A record of a clean unmarked state describes the canonical cleaned state of its lift** at a white corner of
the outer face, with the same naming and enumeration. -/
theorem denotesE_canon_liftAt {K : RecordKit} {r : Record} {nm : Naming} {e : D ≃ Fin r.graph.count}
    (hu : UInv Kt letters decs PM st) (hc : st.Clean) (hp : st.pieces = [.face ds]) (spot : LiftSpot st ds c)
    (hD : DenotesE Kt K r nm e st) : DenotesE Kt K r nm e ((st.liftAt c).canon Kt) := by
  set L := (st.liftAt c).strip with hL
  set Z := L.canonU Kt with hZ
  have hGL : L.ghostLegsAll = [] := lift_strip_ghostLegsAll hu hc spot.white
  set s₀ : OState D := { st with seg := L.seg } with hs₀
  set s₁ : OState D := { s₀ with verts := Z.verts } with hs₁
  have hwhite := fun L' hL' w hw => uinv_face_white hu (L := L') hL' w hw
  -- the contents of the white corners
  have hseg : ∀ d, st.black d = false → st.seg d = L.seg d := by
    intro d hd
    show st.seg d = ((st.liftSeg c) d).filter notMark
    unfold OState.liftSeg
    by_cases hdc : d = c
    · subst hdc
      rw [Function.update_self, List.filter_cons_of_neg (by simp [notMark]),
        List.filter_cons_of_neg (by simp [notMark]), filter_notMark_of_legs (hu.seg_legs d hd)]
    · rw [Function.update_of_ne hdc, filter_notMark_of_legs (hu.seg_legs d hd)]
  have h₀ : st.Similar Kt.dim s₀ :=
    ⟨rfl, List.Perm.refl _, List.Perm.refl _, rfl, rfl, hseg, rfl, rfl, List.Perm.refl _, List.Perm.refl _,
      hwhite, fun _ _ => rfl, ⟨st.whites, List.Perm.refl _, List.forall₂_same.mpr fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩⟩
  -- the trees
  have h₁ : CleanAlike s₀ s₁ := by
    refine ⟨rfl, fun _ => rfl, fun _ => rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    show List.Forall₂ _ st.verts ((((st.verts.map fun v => if c ∈ v.ds then
      (⟨v.root, v.ds, st.liftTree v c⟩ : VRec D) else v).map fun v =>
        (⟨v.root, v.ds, CTree.stripMarks v.tree⟩ : VRec D)).map fun v => (⟨v.root, v.ds, v.tree.gclean⟩ : VRec D)))
    rw [List.map_map, List.map_map]
    refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun v hv => ?_)
    refine ⟨by by_cases hcv : c ∈ v.ds <;> simp [hcv], by by_cases hcv : c ∈ v.ds <;> simp [hcv], ?_⟩
    have := (lifted_strip_tree_facts hu hc spot.white hv).1
    by_cases hcv : c ∈ v.ds <;> simpa [hcv] using this
  -- the canonical state
  have hfr : (fun e => if e ∈ L.blacks.flatten then fringeClean (L.fringes e) else L.fringes e) = st.fringes := by
    funext e
    split
    · rename_i he; exact (fringeClean_of_none (hc.1.2 e he)).1
    · rfl
  have hcb : L.canonBase.deco = L.deco := by
    have hs : (fun d => (L.seg d).filter (ghostKeep L.ghostLegsAll)) = L.seg := by
      funext d; rw [hGL, filter_ghostKeep_nil]
    show (OState.canonBase L).deco = L.deco
    unfold OState.canonBase
    simp only [OState.deco, hfr, hs]
    rfl
  have hdeco₀ : L.deco = s₀.deco := rfl
  have hreadL : ∀ L' : List D, L.canonBase.deco.reading L' = L.deco.reading L' := fun L' => by rw [hcb]
  have hout₀ : L.frame.outerReading = s₀.frame.outerReading := by
    show Frame.outerReading ⟨L.deco, _, _, _, L.pieces, _, _, _, _⟩ = Frame.outerReading ⟨s₀.deco, _, _, _, s₀.pieces, _, _, _, _⟩
    rw [hdeco₀]; rfl
  have houtB : L.canonBase.frame.outerReading = L.frame.outerReading := by
    show Frame.outerReading ⟨L.canonBase.deco, _, _, _, L.pieces, _, _, _, _⟩ =
      Frame.outerReading ⟨L.deco, _, _, _, L.pieces, _, _, _, _⟩
    rw [hcb]; rfl
  have hreaders : ∀ N : List ℕ, readers L.ghostList N = [] := fun N =>
    vac_readers_nil fun n _ h => by
      have : n ∈ L.ghostLegsAll := h
      rw [hGL] at this; simp at this
  have hds : ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
    List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
  have hndO : (itemLegs st.frame.outerReading).Nodup := by
    rw [OState.outerReading_face hp]
    unfold afterMark
    rw [itemLegs_rotate]
    exact List.nodup_rotate.mpr (uinv_reading_legs_nodup hu hds)
  have h₂ : s₁.Similar Kt.dim Z := by
    refine ⟨rfl, List.Perm.refl _, List.Perm.refl _, rfl, rfl, fun d _ => ?_, ?_, rfl, ?_, List.Perm.refl _,
      hwhite, fun l hl => ?_, ⟨Z.whites, List.Perm.refl _, ?_⟩⟩
    · show L.seg d = (L.seg d).filter (ghostKeep L.ghostLegsAll)
      rw [hGL, filter_ghostKeep_nil]
    · show st.fringes = fun e => if e ∈ L.blacks.flatten then fringeClean (L.fringes e) else L.fringes e
      rw [hfr]
    · show st.legs.Perm (L.legs.filter fun n => !decide (n ∈ L.ghostLegsAll))
      rw [hGL]; simp only [List.not_mem_nil, decide_false, Bool.not_false, List.filter_true]
      exact List.Perm.refl _
    · show st.outerMap l = ghostCapMap _ L.ghostList (itemLegs L.frame.outerReading)
        (itemLegs L.canonBase.frame.outerReading) L.outerMap l
      have hlen : l.length = (itemLegs st.frame.outerReading).length := by
        have := List.Forall₂.length_eq hl
        simp only [List.length_map] at this
        rw [← this]
        show (itemLegs s₀.frame.outerReading).length = _
        rw [← h₀.outerReading_eq]
      rw [houtB, hout₀, ← h₀.outerReading_eq,
        vac_ghostCapMap_none _ (hreaders _) hndO _ hlen]
      have h₁' := spot.strip_outerMap_legs hu hp fun n => l.getD ((itemLegs st.frame.outerReading).idxOf n) 0
      rw [show (st.liftAt c).strip.frame.outerReading = st.frame.outerReading by
        rw [← hL, hout₀, ← h₀.outerReading_eq], map_getD_idxOf_legs hndO hlen] at h₁'
      exact h₁'.symm
    · show List.Forall₂ _ st.whites (L.whites.map _)
      rw [List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun w hw => ⟨rfl, fun l hl => ?_⟩
      have hLw : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
        List.mem_append_left _ (List.mem_map_of_mem hw)
      have hr : L.deco.reading w.ds = st.deco.reading w.ds := by
        rw [hdeco₀]; exact (h₀.reading_eq (hwhite _ hLw)).symm
      have hlen : l.length = (itemLegs (L.deco.reading w.ds)).length := by
        have := List.Forall₂.length_eq hl
        simp only [List.length_map] at this
        rw [← this]
        show (itemLegs (s₀.deco.reading w.ds)).length = _
        rfl
      show w.R l = ghostCapMap _ L.ghostList (itemLegs (L.deco.reading w.ds))
        (itemLegs (L.canonBase.deco.reading w.ds)) w.R l
      rw [hreadL, vac_ghostCapMap_none _ (hreaders _) (by rw [hr]; exact uinv_reading_legs_nodup hu hLw) _ hlen]
  exact ((hD.of_similar h₀).of_cleanAlike h₁).of_similar h₂

end Bridge

end SymPlGH.Paper.Section14Record
