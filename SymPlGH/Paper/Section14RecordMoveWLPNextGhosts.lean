module

public import SymPlGH.Paper.Section14RecordFringeGhostMatch
public import SymPlGH.Paper.Section14OpenUnmarkedWLPWith
public import SymPlGH.Paper.Section14RecordMoveWBClearGhostFreeStages

/-!
# The ghosts after the unshaded doubled leaf on the re-lifted state (Lemma 14.11, Lemma 14.23)

Let `Y` be a clean unmarked state, lifted at a place `c'` of its outer face away from the tip of a white doubled leaf,
with its records listed as the move reads them (`c₀`, with the data of the move for the plan `pl`). After the move for
a term with a datum whose decoder child is a decoder or none, the state stripped of its marks has:

* no strip over a ghost in its vertex trees (`wlpNext_verts_noGhostStrip`): the tree of the hub has the decoder of
  the term and the further legs of the old hub tree, and every other tree is a tree of the lift, whose marks stripped
  leave stubs;
* fringes along its black faces with no ghost child, each one not a ghost or an empty COPY vertex
  (`wlpNext_fringes`): those of `Y`, and the interval of the move renamed, whose tree of the leaf is a tree of `Y`;
* legless ghosts (`wlpNext_leglessGhosts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Paper.Section14OpenUnmarked SymPlGH.Paper.Section14Record

variable {D : Type} [Fintype D] [DecidableEq D]

/-! ## Forests from lists -/

theorem CForest.substAt_ofList_wlp (k : ℕ) (S : CTree) :
    ∀ L : List CTree, (CForest.ofList L).substAt k S = CForest.ofList (L.map fun t => t.substAt k S)
  | [] => rfl
  | t :: L => by
    show CForest.cons (t.substAt k S) ((CForest.ofList L).substAt k S) = _
    rw [CForest.substAt_ofList_wlp k S L]; rfl

theorem stripMarks_copy_ofList (L : List CTree) :
    (CTree.copy (CForest.ofList L)).stripMarks = CTree.copy (CForest.ofList (L.map CTree.stripMarks)) := by
  unfold CTree.stripMarks
  simp only [CTree.substAt, CForest.substAt_ofList_wlp, List.map_map]
  rfl

theorem noGhostStripF_ofList : ∀ L : List CTree, CForest.NoGhostStripF (CForest.ofList L) ↔ ∀ t ∈ L, t.NoGhostStrip
  | [] => by simp [CForest.NoGhostStripF, CForest.ofList]
  | t :: L => by
    show (t.NoGhostStrip ∧ CForest.NoGhostStripF (CForest.ofList L)) ↔ _
    rw [noGhostStripF_ofList L]
    simp

omit [Fintype D] [DecidableEq D] in
theorem VRec.pullTo_tree_wlp {E : Type} (f : E ↪ D) {u : VRec D} {w : VRec E} (h : VRec.pullTo f u = some w) :
    w.tree = u.tree := by
  unfold VRec.pullTo at h
  split at h
  · cases h
  · injection h with h; rw [← h]

/-! ## The lift -/

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **The trees of the lift of a clean unmarked state, the marks stripped, have no strip over a ghost.** -/
theorem lift_strip_noGhostStrip {Y : OState D} (hu : UInv Kt letters decs PM Y) (hc : Y.Clean) {c : D}
    (hcw : Y.black c = false) {w : VRec D} (hw : w ∈ (Y.liftAt c).verts) : w.tree.stripMarks.NoGhostStrip := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  have n₁ : markOne ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inl rfl) rfl
  have n₂ : markTwo ∉ v.tree.leaves := fun h => uinv_leaf_ne_mark hu hv h (Or.inr rfl) rfl
  have hbl : Y.black (Y.S.left c) = true := by
    have h₁ := Y.C.colour_at_next_vertex (Y.S.left c)
    unfold OState.black at hcw ⊢
    rw [h₁, hcw]; rfl
  obtain ⟨hk₁, hk₂⟩ := hu.cname_mark (Y.S.left c) hbl
  split
  · exact noGhostStrip_liftStrip Y v c n₁ n₂ hk₁ hk₂ (hc.2 v hv)
  · show v.tree.stripMarks.NoGhostStrip
    rw [CTree.stripMarks_of_not n₁ n₂]; exact hc.2 v hv

/-! ## The state after the move -/

section Next

variable {vac : Letter → ℕ → ℂ} {Y : OState D} (hu : UInv Kt letters decs PM Y) (hc : Y.Clean) {ds : List D}
  {c' : D} (spot : LiftSpot Y ds c') {vs : List (VRec D)} {bs : List (List D)} {ws : List (WRec D)}
  (hvp : vs.Perm (Y.liftAt c').verts) {pl : LeafPlan D}
  (dat : LeafData Kt decs ((Y.liftAt c').withRecords vs bs ws) pl)
  (move : LeafAt ((Y.liftAt c').withRecords vs bs ws).S ((Y.liftAt c').withRecords vs bs ws).OuterP
    ((Y.liftAt c').withRecords vs bs ws).markedP pl.d) (τ : NFTerm)
  (x : (List ℕ → List ℕ → ℂ) × (List ℕ → ℂ) × Word × ℂ × (ℕ → List ℕ → ℂ) × List CTree × List ℕ)

include hu hc spot hvp dat in
/-- **The vertex trees after the move for a term, the marks stripped, have no strip over a ghost**, when the decoder
child of the datum is a decoder or none. -/
theorem wlpNext_verts_noGhostStrip (hdec : x.2.2.2.2.2.1 = [] ∨ ∃ k n, x.2.2.2.2.2.1 = [.decoder k n]) :
    ∀ v ∈ (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.verts,
      v.tree.NoGhostStrip := by
  set c₀ := (Y.liftAt c').withRecords vs bs ws with hc₀
  have hlift : ∀ u ∈ c₀.verts, u.tree.stripMarks.NoGhostStrip := fun u hu' =>
    lift_strip_noGhostStrip hu hc spot.white (hvp.subset hu')
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  obtain ⟨u, hu', hpu⟩ := List.mem_filterMap.mp hw
  show w.tree.stripMarks.NoGhostStrip
  rw [VRec.pullTo_tree_wlp _ hpu]
  rcases List.mem_cons.mp hu' with rfl | hr
  · -- the hub
    have hH := hlift _ (by rw [dat.verts]; exact List.mem_cons_self)
    simp only [OState.lpH] at hH
    rw [show (CForest.ofList (stackOn pl.ps (.leaf (c₀.cname (c₀.lpKi pl))) :: pl.Th)) =
      CForest.ofList ([stackOn pl.ps (.leaf (c₀.cname (c₀.lpKi pl)))] ++ pl.Th) from rfl, stripMarks_copy_ofList] at hH
    show (CTree.copy (CForest.ofList (x.2.2.2.2.2.1 ++ pl.Th))).stripMarks.NoGhostStrip
    rw [stripMarks_copy_ofList]
    show CForest.NoGhostStripF _
    rw [noGhostStripF_ofList]
    have hH' := (noGhostStripF_ofList _).mp hH
    intro t ht
    rw [List.map_append] at ht hH'
    rcases List.mem_append.mp ht with ht | ht
    · rcases hdec with h | ⟨k, n, h⟩
      · rw [h] at ht; simp at ht
      · rw [h] at ht
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht; trivial
    · exact hH' t (List.mem_append_right _ ht)
  · exact hlift u (by rw [dat.verts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))

include hvp dat in
/-- **The tree of the leaf is a tree of `Y`**, away from the place of the marks. -/
theorem wlpNext_leaf_tree (hcd : ¬ Y.S.left.SameCycle c' pl.d) :
    ∃ v ∈ Y.verts, v.tree = pl.Tu := by
  set c₀ := (Y.liftAt c').withRecords vs bs ws with hc₀
  have hm : c₀.lpU pl ∈ (Y.liftAt c').verts := hvp.subset (by
    show c₀.lpU pl ∈ c₀.verts
    rw [dat.verts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
  refine ⟨v, hv, ?_⟩
  by_cases hcv : c' ∈ v.ds
  · simp only [hcv, ite_true] at he
    have hds : v.ds = [c₀.S.left pl.d] := congrArg VRec.ds he
    rw [hds, List.mem_singleton] at hcv
    exact absurd (by rw [hcv]; exact Equiv.Perm.SameCycle.symm ⟨1, by simp; rfl⟩) hcd
  · simp only [hcv, ite_false] at he
    rw [he]; rfl

include hu hc hvp dat in
/-- **The fringes along the black faces after the move** have no ghost child, and each one is not a ghost or is an
empty COPY vertex. -/
theorem wlpNext_fringes (hc₀ : OpenInv Kt letters decs PM ((Y.liftAt c').withRecords vs bs ws))
    (hcd : ¬ Y.S.left.SameCycle c' pl.d) :
    ∀ e ∈ (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.blacks.flatten,
      ∀ f ∈ (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.fringes e,
        f.2.hasGhost = false ∧ (f.2.isGhost = false ∨ f.2 = .copy .nil) := by
  set c₀ := (Y.liftAt c').withRecords vs bs ws with hc₀def
  -- the fringes of `Y` along its black faces
  have hY : ∀ y, c₀.C.faceColour y = true → ∀ f ∈ Y.fringes y, f.2.hasGhost = false ∧ f.2.isGhost = false := by
    intro y hy f hf
    have hyb : y ∈ Y.blacks.flatten := (uinv_mem_blacks_iff hu y).mpr hy
    have := hc.1.2 y hyb
    have hfg : fringeHasGhost f = false := by
      rw [List.any_eq_false] at this
      simpa using this f hf
    simp only [fringeHasGhost, Bool.or_eq_false_iff] at hfg
    exact ⟨hfg.2, hfg.1⟩
  have hbl : ∀ y ∈ c₀.blacks.flatten, c₀.C.faceColour y = true := by
    intro y hy
    obtain ⟨L, hL, hyL⟩ := List.mem_flatten.mp hy
    exact (hc₀.inv.records.blackCycle L hL).2 y hyL
  have hhead : ∀ y ∈ c₀.S.right pl.d :: c₀.S.left pl.d :: pl.Fr, c₀.C.faceColour y = true := fun y hy =>
    hbl y (by rw [dat.blacks]; exact List.mem_flatten.mpr ⟨_, List.mem_cons_self, hy⟩)
  -- the tree of the leaf
  obtain ⟨v, hv, hvT⟩ := wlpNext_leaf_tree hvp dat hcd
  have hTu : pl.Tu.hasGhost = false ∧ (pl.Tu.isGhost = false ∨ pl.Tu = .copy .nil) := by
    rw [← hvT]
    refine ⟨hc.1.1 v hv, ?_⟩
    cases hg : v.tree.isGhost
    · exact .inl rfl
    · exact .inr (CTree.eq_nil_of_isGhost (hc.2 v hv) hg)
  intro e he f hf
  have hfl : ((move.cut c₀.C).flag e) ∈ c₀.blacks.flatten := by
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    have h₀ := (mem_pullList _).mp heL
    rw [dat.blacks]
    rcases List.mem_cons.mp hL₀ with rfl | h
    · exact List.mem_flatten.mpr ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h₀)⟩
    · exact List.mem_flatten.mpr ⟨L₀, List.mem_cons_of_mem _ h, h₀⟩
  have hcol := hbl _ hfl
  have hfe : (((Y.liftAt c').withRecords vs bs ws).lpTermNextWith Kt vac pl τ x move).strip.fringes e =
      Function.update Y.fringes (Y.S.right (Y.S.left⁻¹ (Y.S.right pl.d)))
        (Y.fringes (Y.S.right (Y.S.left⁻¹ (Y.S.right pl.d))) ++
          m2Renamed (Y.fringes (Y.S.right pl.d) ++ (Y.C.shore pl.d, pl.Tu) :: Y.fringes (Y.S.left pl.d)) pl.y')
        ((move.cut c₀.C).flag e) := rfl
  rw [hfe] at hf
  by_cases hk : (move.cut c₀.C).flag e = Y.S.right (Y.S.left⁻¹ (Y.S.right pl.d))
  · rw [hk, Function.update_self] at hf
    rcases List.mem_append.mp hf with hf | hf
    · rw [← hk] at hf; exact ⟨(hY _ hcol f hf).1, .inl (hY _ hcol f hf).2⟩
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      simp only [CTree.isGhost_mapLegs_gf, CTree.hasGhost_mapLegs_gf]
      rcases List.mem_append.mp hg with hg | hg
      · have := hY _ (hhead _ List.mem_cons_self) g hg
        exact ⟨this.1, .inl this.2⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · refine ⟨hTu.1, ?_⟩
          rcases hTu.2 with h | h
          · exact .inl h
          · right; rw [h]; rfl
        · have := hY _ (hhead _ (List.mem_cons_of_mem _ List.mem_cons_self)) g hg
          exact ⟨this.1, .inl this.2⟩
  · rw [Function.update_of_ne hk] at hf
    exact ⟨(hY _ hcol f hf).1, .inl (hY _ hcol f hf).2⟩

end Next

end SymPlGH.Decision.Even.Open
