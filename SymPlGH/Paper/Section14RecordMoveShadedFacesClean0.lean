module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesSides
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer
public import SymPlGH.Paper.Section14RecordMoveShadedTreesFinal
public import SymPlGH.Paper.Section14RecordMoveShadedFacesLink

/-!
# The state after the black bigon of a clean state has ghosts only at `x` and `y` (proof of Lemma 14.23)

After the black bigon of the lift of a clean state, no fringe tree along a black face is or holds a ghost
(`SBCase.fringes_ghostFree`), and every vertex tree other than those of `x` and `y`, the marks stripped, has legless
ghosts (`SBCase.rest_legless`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit}

/-- **No fringe tree along a black face of the state after the black bigon is or holds a ghost**, when the fringes of
the state before, along its black faces, hold none. -/
theorem SBCase.fringes_ghostFree (k : SBCase D) (hcore : BBCore k.S₀ k.pl)
    (hfr : ∀ x ∈ k.S₀.blacks.flatten, (k.S₀.fringes x).any fringeHasGhost = false) :
    ∀ e ∈ (k.next Kt).strip.blacks.flatten, ∀ f ∈ (k.next Kt).strip.fringes e,
      f.2.hasGhost = false ∧ notGhostF f = true := by
  intro e he f hf
  have he' : (k.move₁.cut k.S₀.C).flag e ∈ k.S₀.blacks.flatten := by
    change e ∈ (k.pl.restB.map (pullList (k.move₁.cut k.S₀.C).flag)).flatten at he
    obtain ⟨L, hL, heL⟩ := List.mem_flatten.mp he
    obtain ⟨L₀, hL₀, rfl⟩ := List.mem_map.mp hL
    rw [hcore.blacks]
    exact List.mem_flatten.mpr ⟨L₀, List.mem_cons_of_mem _ hL₀, (mem_pullList (k.move₁.cut k.S₀.C).flag).mp heL⟩
  have hf' : f ∈ k.S₀.fringes ((k.move₁.cut k.S₀.C).flag e) := hf
  have h := List.any_eq_false.mp (hfr _ he') f hf'
  simp only [fringeHasGhost, Bool.or_eq_true, not_or, Bool.not_eq_true] at h
  exact ⟨h.2, by simp [notGhostF, h.1]⟩

/-! ## Trees without ghost strips -/

mutual
theorem CTree.clean_nil_of_fades_sb : ∀ {t : CTree}, t.NoGhostStrip → t.Fades → t.clean = .copy .nil
  | .copy cs, hn, hf => by
    rw [CTree.clean_copy, CForest.clean_nil_of_fades_sb (cs := cs) hn hf]
    rfl
  | .strip _ _ _ c, hn, hf => by
    have h2 : c.clean.isEmptyCopy = false := hn.2.1
    rw [CTree.clean_nil_of_fades_sb hn.2.2 hf] at h2
    exact absurd h2 (by decide)
  | .decoder _ _, _, hf => by simp [CTree.Fades] at hf
  | .leaf _, _, hf => by simp [CTree.Fades] at hf

theorem CForest.clean_nil_of_fades_sb : ∀ {cs : CForest}, cs.NoGhostStripF → cs.FadesF → cs.clean = .nil
  | .nil, _, _ => rfl
  | .cons t rest, hn, hf => by
    have h₁ := CTree.clean_nil_of_fades_sb hn.1 hf.1
    have h₂ := CForest.clean_nil_of_fades_sb hn.2 hf.2
    simp only [CForest.clean, h₁, isEmptyCopy_nil, ↓reduceIte, h₂]
end

mutual
/-- A tree without ghost strips has legless ghosts. -/
theorem CTree.legless_of_noGhostStrip : ∀ {t : CTree}, t.NoGhostStrip → t.LeglessGhosts
  | .copy cs, hn => CForest.legless_of_noGhostStrip (cs := cs) hn
  | .strip _ _ _ c, hn => by
    refine ⟨fun hf => ?_, CTree.legless_of_noGhostStrip (t := c) hn.2.2⟩
    have h2 : c.clean.isEmptyCopy = false := hn.2.1
    rw [CTree.clean_nil_of_fades_sb hn.2.2 hf] at h2
    exact absurd h2 (by decide)
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.legless_of_noGhostStrip : ∀ {cs : CForest}, cs.NoGhostStripF → cs.LeglessGhostsF
  | .nil, _ => trivial
  | .cons _ _, hn => ⟨CTree.legless_of_noGhostStrip hn.1, CForest.legless_of_noGhostStrip hn.2⟩
end

/-! ## Substitution of a tree that does not fade -/

mutual
theorem CTree.fades_of_substAt {k : ℕ} {S : CTree} (hS : ¬ S.Fades) : ∀ {t : CTree}, (t.substAt k S).Fades → t.Fades
  | .copy cs, h => CForest.fades_of_substAt hS (cs := cs) h
  | .strip _ _ _ c, h => CTree.fades_of_substAt hS (t := c) h
  | .decoder _ _, h => h
  | .leaf j, h => by
    simp only [CTree.substAt] at h
    split at h
    · exact absurd h hS
    · exact h

theorem CForest.fades_of_substAt {k : ℕ} {S : CTree} (hS : ¬ S.Fades) : ∀ {cs : CForest},
    (cs.substAt k S).FadesF → cs.FadesF
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.fades_of_substAt hS h.1, CForest.fades_of_substAt hS h.2⟩
end

mutual
/-- **Legless ghosts survive the substitution of a tree with legless ghosts that does not fade.** -/
theorem CTree.legless_substAt {k : ℕ} {S : CTree} (hS : S.LeglessGhosts) (hSf : ¬ S.Fades) :
    ∀ {t : CTree}, t.LeglessGhosts → (t.substAt k S).LeglessGhosts
  | .copy cs, h => CForest.legless_substAt hS hSf (cs := cs) h
  | .strip _ _ _ c, h => ⟨fun hf => h.1 (CTree.fades_of_substAt hSf hf), CTree.legless_substAt hS hSf h.2⟩
  | .decoder _ _, h => h
  | .leaf j, h => by
    simp only [CTree.substAt]
    split
    · exact hS
    · exact h

theorem CForest.legless_substAt {k : ℕ} {S : CTree} (hS : S.LeglessGhosts) (hSf : ¬ S.Fades) :
    ∀ {cs : CForest}, cs.LeglessGhostsF → (cs.substAt k S).LeglessGhostsF
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.legless_substAt hS hSf h.1, CForest.legless_substAt hS hSf h.2⟩
end

/-! ## The lifted records of a clean state, the marks stripped -/

variable {letters : List ℕ} {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- The leaves of a vertex tree of an unmarked state are names of black corners, never the marks. -/
theorem uinv_marks_not_leaves {st : OState D} (hu : UInv Kt letters decs PM st) {u : VRec D} (hu' : u ∈ st.verts) :
    markOne ∉ u.tree.leaves ∧ markTwo ∉ u.tree.leaves := by
  have key : ∀ m, m ∈ u.tree.leaves → ∃ y, st.black y = true ∧ st.cname y = m := by
    intro m hm
    rw [CTree.leaves_eq_items, hu.items u hu'] at hm
    obtain ⟨x, hx, hxm⟩ := List.mem_filterMap.mp hm
    obtain ⟨L, hL, hxy⟩ := List.mem_flatten.mp hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hL
    unfold OState.cornerItems at hxy
    split at hxy
    · next hb =>
      simp only [List.mem_singleton] at hxy
      subst hxy
      exact ⟨y, hb, by simpa using hxm⟩
    · next hb =>
      obtain ⟨n, rfl⟩ := hu.seg_legs y (by simpa using hb) x hxy
      simp at hxm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, hb, he⟩ := key _ h; exact (hu.cname_mark y hb).1 he
  · obtain ⟨y, hb, he⟩ := key _ h; exact (hu.cname_mark y hb).2 he

/-- **A lifted record of a clean state, the marks stripped, has legless ghosts.** -/
theorem lifted_strip_legless {st : OState D} (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c : D}
    (hcw : st.black c = false) {u : VRec D} (hu' : u ∈ st.verts) :
    (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec D) else u).tree.stripMarks.LeglessGhosts := by
  have hT : u.tree.LeglessGhosts := CTree.legless_of_noGhostStrip (hc.2 u hu')
  obtain ⟨m₁, m₂⟩ := uinv_marks_not_leaves hu hu'
  have hid : u.tree.stripMarks = u.tree := by
    unfold CTree.stripMarks
    rw [CTree.substAt_of_not_mem _ _ _ m₁, CTree.substAt_of_not_mem _ _ _ m₂]
  split
  · show (st.liftTree u c).stripMarks.LeglessGhosts
    unfold OState.liftTree
    split
    · unfold CTree.stripMarks
      simp only [CTree.substAt, CForest.substAt, ite_true, CTree.substAt_of_not_mem _ _ _ m₁,
        CTree.substAt_of_not_mem _ _ _ m₂]
      have h12 : markTwo ≠ markOne := by decide
      simp only [h12, ite_false]
      exact ⟨trivial, trivial, hT, trivial⟩
    · have hbl : st.black (st.S.left c) = true := by
        unfold OState.black at hcw ⊢
        rw [st.C.colour_at_next_vertex, hcw]; rfl
      obtain ⟨hc₁, hc₂⟩ := hu.cname_mark _ hbl
      unfold CTree.stripMarks
      rw [CTree.substAt_substAt _ _ _ _ (Ne.symm hc₁) _ m₁,
        CTree.substAt_substAt _ _ _ _ (Ne.symm hc₂) _ m₂]
      have h21 : markTwo ≠ markOne := by decide
      have h12 : markOne ≠ markTwo := by decide
      refine CTree.legless_substAt ?_ ?_ hT
      · simp [CTree.substAt, CForest.substAt, hc₁, hc₂, h21, h12, CTree.LeglessGhosts, CForest.LeglessGhostsF]
      · simp [CTree.substAt, CForest.substAt, hc₁, hc₂, h21, h12, CTree.Fades, CForest.FadesF]
  · rw [hid]; exact hT

/-- **The other records of the normal form of a black bigon** of the lift of an unmarked state are lifted records of
the state. -/
theorem bbNorm_rest_lifted {st : OState D} (hu : UInv Kt letters decs PM st) {c e₀ : D} {pl : BBPlan D}
    (hcore : BBCore ((st.liftAt c).bbNorm e₀) pl) :
    ∀ v ∈ pl.restV, ∃ u ∈ st.verts, v = if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec D) else u := by
  intro v hv
  have hverts : ((st.liftAt c).bbNorm e₀).verts =
      (st.liftAt c).bbVX e₀ :: (st.liftAt c).bbVY e₀ :: (st.liftAt c).bbVRest₂ e₀ := rfl
  rw [hcore.verts] at hverts
  simp only [List.cons.injEq] at hverts
  rw [hverts.2.2] at hv
  obtain ⟨hv₁, hy⟩ := List.mem_filter.mp hv
  obtain ⟨hv₂, hx⟩ := List.mem_filter.mp hv₁
  have hv₃ : v ∈ (st.liftAt c).verts.map fun w => w.reroot (st.liftAt c).cname
      (bbRoots (st.liftAt c).S e₀ w) := hv₂
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv₃
  have hw' : w ∈ st.verts.map fun u => if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec D) else u := hw
  obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hw'
  refine ⟨u, hu', ?_⟩
  set w := if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec D) else u with hwdef
  have hrd : w.root = u.root ∧ w.ds = u.ds := by rw [hwdef]; split <;> exact ⟨rfl, rfl⟩
  obtain ⟨j, hj⟩ := VRec.reroot_list (st.liftAt c).cname w (bbRoots (st.liftAt c).S e₀ w)
  have hmem : ∀ z, z ∈ (w.reroot (st.liftAt c).cname (bbRoots (st.liftAt c).S e₀ w)).root ::
      (w.reroot (st.liftAt c).cname (bbRoots (st.liftAt c).S e₀ w)).ds ↔ z ∈ w.root :: w.ds := fun z => by
    rw [hj, List.mem_rotate]
  have he₁ : e₀ ∉ w.root :: w.ds := fun h => by
    simp only [Bool.not_eq_true', recordHas, decide_eq_false_iff_not] at hx
    exact hx ((hmem e₀).mpr h)
  have he₂ : facePerm (st.liftAt c).S e₀ ∉ w.root :: w.ds := fun h => by
    simp only [Bool.not_eq_true', recordHas, decide_eq_false_iff_not] at hy
    exact hy ((hmem _).mpr h)
  have hroot : bbRoots (st.liftAt c).S e₀ w = w.root := by
    unfold bbRoots
    rw [if_neg he₁, if_neg he₂]
  have hnd := (hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')).2.1
  have hnr : w.root ∉ w.ds := by
    rw [hrd.1, hrd.2]
    exact (List.nodup_cons.mp hnd).1
  rw [hroot, VRec.reroot_of_not_mem _ _ _ hnr]

/-- **The other records after the black bigon of the lift of a clean state, the marks stripped, have legless
ghosts.** -/
theorem SBCase.rest_legless {st : OState D} (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c e₀ : D}
    (hcw : st.black c = false) (k : SBCase D) (hS : k.S₀ = (st.liftAt c).bbNorm e₀) (hcore : BBCore k.S₀ k.pl) :
    ∀ v ∈ k.pl.restV.filterMap (VRec.pullTo (k.move₁.cut k.S₀.C).flag), v.tree.stripMarks.LeglessGhosts := by
  intro v hv
  obtain ⟨v₀, hv₀, hpull⟩ := List.mem_filterMap.mp hv
  rw [VRec.pullTo_tree hpull]
  rw [hS] at hcore
  obtain ⟨u, hu', rfl⟩ := bbNorm_rest_lifted hu hcore v₀ hv₀
  exact lifted_strip_legless hu hc hcw hu'

/-- **No fringe tree along a black face after the black bigon of the lift of a clean state is or holds a ghost.** -/
theorem SBCase.fringes_ghostFree_clean {st : OState D} (hc : st.Clean) {c e₀ : D} (k : SBCase D)
    (hS : k.S₀ = (st.liftAt c).bbNorm e₀) (hcore : BBCore k.S₀ k.pl) :
    ∀ e ∈ (k.next Kt).strip.blacks.flatten, ∀ f ∈ (k.next Kt).strip.fringes e,
      f.2.hasGhost = false ∧ notGhostF f = true := by
  refine SBCase.fringes_ghostFree k hcore fun x hx => ?_
  rw [hS] at hx ⊢
  have hfx : ((st.liftAt c).bbNorm e₀).fringes x = st.fringes x := rfl
  rw [hfx]
  refine hc.1.2 x ?_
  have hb : ((st.liftAt c).bbNorm e₀).blacks = (st.liftAt c).bbBlacksN e₀ := rfl
  rw [hb] at hx
  obtain ⟨L, hL, hxL⟩ := List.mem_flatten.mp hx
  rcases List.mem_cons.mp hL with rfl | hL
  · have hxL' := List.mem_rotate.mp hxL
    unfold OState.bbBface at hxL'
    by_cases hne : pick ((st.liftAt c).bbRerooted e₀).blacks (listHas e₀) [] = []
    · rw [hne] at hxL'; simp at hxL'
    · exact List.mem_flatten.mpr ⟨_, pick_mem_of_ne hne, hxL'⟩
  · exact List.mem_flatten.mpr ⟨L, (List.mem_filter.mp hL).1, hxL⟩

end SymPlGH.Paper.Section14Record