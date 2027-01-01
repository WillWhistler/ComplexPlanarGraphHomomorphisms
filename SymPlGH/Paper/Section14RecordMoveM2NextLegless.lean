module

public import SymPlGH.Paper.Section14RecordMoveCleanLegless
public import SymPlGH.Paper.Section14RecordMoveM2DenotesAll

/-!
# The ghosts after the contraction have no legs (Lemma 14.8 with Lemma 14.23)

A tree that fades is a ghost or holds one (`CTree.isGhost_or_hasGhost_of_fades`), so a tree without ghosts that is not
a ghost has legless ghosts (`CTree.leglessGhosts_of_noGhost`); a tree without ghost strips has legless ghosts too
(`CTree.leglessGhosts_of_noGhostStrip`). Renaming the legs keeps legless ghosts, and so does re-rooting with a tree that
does not fade attached at the old root leg, the re-rooted tree then not fading (`CTree.leglessGhosts_rerootIn`,
`CTree.not_fades_rerootIn`). A tree fades exactly when its cleaned tree does.

After the contraction of a clean state at a dart whose first neighbour stands for a tree that is not an empty equality
tensor, the state has legless ghosts (`M2Run.next_leglessGhosts`): the merged tree carries the strip of the interval
above the tree of the first neighbour, which does not fade.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Trees that fade -/

mutual
/-- **A tree that fades is a ghost or holds one.** -/
theorem CTree.isGhost_or_hasGhost_of_fades : ∀ {t : CTree}, t.Fades → t.isGhost = true ∨ t.hasGhost = true
  | .copy cs, h => by
    rcases CForest.nil_or_hasGhost_of_fades (cs := cs) h with e | e
    · subst e; exact Or.inl rfl
    · exact Or.inr e
  | .strip _ _ _ c, h => CTree.isGhost_or_hasGhost_of_fades (t := c) h
  | .decoder _ _, h => by simp [CTree.Fades] at h
  | .leaf _, h => by simp [CTree.Fades] at h

theorem CForest.nil_or_hasGhost_of_fades : ∀ {cs : CForest}, cs.FadesF → cs = .nil ∨ cs.hasGhost = true
  | .nil, _ => Or.inl rfl
  | .cons t rest, h => by
    right
    rcases CTree.isGhost_or_hasGhost_of_fades h.1 with e | e <;> simp [CForest.hasGhost, e]
end

mutual
/-- **A tree without ghosts that is not a ghost has legless ghosts.** -/
theorem CTree.leglessGhosts_of_noGhost : ∀ {t : CTree}, t.hasGhost = false → t.isGhost = false → t.LeglessGhosts
  | .copy cs, hg, _ => CForest.leglessGhosts_of_noGhost (cs := cs) hg
  | .strip _ _ _ c, hg, hi => by
    have hg' : c.hasGhost = false := hg
    have hi' : c.isGhost = false := hi
    refine ⟨fun hf => ?_, CTree.leglessGhosts_of_noGhost hg' hi'⟩
    rcases CTree.isGhost_or_hasGhost_of_fades hf with e | e
    · rw [hi'] at e; exact absurd e (by decide)
    · rw [hg'] at e; exact absurd e (by decide)
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.leglessGhosts_of_noGhost : ∀ {cs : CForest}, cs.hasGhost = false → cs.LeglessGhostsF
  | .nil, _ => trivial
  | .cons t rest, hg => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at hg
    exact ⟨CTree.leglessGhosts_of_noGhost hg.1.2 hg.1.1, CForest.leglessGhosts_of_noGhost hg.2⟩
end

mutual
/-- A tree without ghost strips that fades cleans to an empty equality tensor. -/
theorem CTree.clean_nil_of_fades : ∀ {t : CTree}, t.NoGhostStrip → t.Fades → t.clean = .copy .nil
  | .copy cs, hn, hf => by
    rw [CTree.clean_copy, CForest.clean_nil_of_fades (cs := cs) hn hf]
    rfl
  | .strip _ _ _ c, hn, hf => by
    have h2 : c.clean.isEmptyCopy = false := hn.2.1
    rw [CTree.clean_nil_of_fades hn.2.2 hf] at h2
    exact absurd h2 (by decide)
  | .decoder _ _, _, hf => by simp [CTree.Fades] at hf
  | .leaf _, _, hf => by simp [CTree.Fades] at hf

theorem CForest.clean_nil_of_fades : ∀ {cs : CForest}, cs.NoGhostStripF → cs.FadesF → cs.clean = .nil
  | .nil, _, _ => rfl
  | .cons t rest, hn, hf => by
    have h₁ := CTree.clean_nil_of_fades hn.1 hf.1
    have h₂ := CForest.clean_nil_of_fades hn.2 hf.2
    simp only [CForest.clean, h₁, isEmptyCopy_nil, ↓reduceIte, h₂]
end

mutual
/-- **A tree without ghost strips has legless ghosts.** -/
theorem CTree.leglessGhosts_of_noGhostStrip : ∀ {t : CTree}, t.NoGhostStrip → t.LeglessGhosts
  | .copy cs, hn => CForest.leglessGhosts_of_noGhostStrip (cs := cs) hn
  | .strip _ _ _ c, hn => by
    refine ⟨fun hf => ?_, CTree.leglessGhosts_of_noGhostStrip (t := c) hn.2.2⟩
    have h2 : c.clean.isEmptyCopy = false := hn.2.1
    rw [CTree.clean_nil_of_fades hn.2.2 hf] at h2
    exact absurd h2 (by decide)
  | .decoder _ _, _ => trivial
  | .leaf _, _ => trivial

theorem CForest.leglessGhosts_of_noGhostStrip : ∀ {cs : CForest}, cs.NoGhostStripF → cs.LeglessGhostsF
  | .nil, _ => trivial
  | .cons _ _, hn => ⟨CTree.leglessGhosts_of_noGhostStrip hn.1, CForest.leglessGhosts_of_noGhostStrip hn.2⟩
end

/-- A tree without ghost strips nor ghosts that fades is an empty equality tensor. -/
theorem CTree.eq_nil_of_fades {t : CTree} (hn : t.NoGhostStrip) (hg : t.hasGhost = false) (hf : t.Fades) :
    t = .copy .nil := by
  rcases CTree.isGhost_or_hasGhost_of_fades hf with e | e
  · exact CTree.eq_nil_of_isGhost hn e
  · rw [hg] at e; exact absurd e (by decide)

/-! ## Renaming the legs -/

variable (σ : ℕ → ℕ)

mutual
theorem CTree.fades_of_mapLegs : ∀ {t : CTree}, (t.mapLegs σ).Fades → t.Fades
  | .copy cs, h => CForest.fades_of_mapLegs (cs := cs) h
  | .strip _ _ _ c, h => CTree.fades_of_mapLegs (t := c) h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.fades_of_mapLegs : ∀ {cs : CForest}, (cs.mapLegs σ).FadesF → cs.FadesF
  | .nil, h => h
  | .cons _ _, h => ⟨CTree.fades_of_mapLegs h.1, CForest.fades_of_mapLegs h.2⟩
end

mutual
/-- **Renaming the legs keeps legless ghosts.** -/
theorem CTree.leglessGhosts_mapLegs : ∀ {t : CTree}, t.LeglessGhosts → (t.mapLegs σ).LeglessGhosts
  | .copy cs, h => CForest.leglessGhosts_mapLegs (cs := cs) h
  | .strip _ a b c, h => by
    refine ⟨fun hf => ?_, CTree.leglessGhosts_mapLegs (t := c) h.2⟩
    obtain ⟨ha, hb⟩ := h.1 (CTree.fades_of_mapLegs σ hf)
    rw [ha, hb]
    exact ⟨rfl, rfl⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.leglessGhosts_mapLegs : ∀ {cs : CForest}, cs.LeglessGhostsF → (cs.mapLegs σ).LeglessGhostsF
  | .nil, h => h
  | .cons _ _, h => ⟨CTree.leglessGhosts_mapLegs h.1, CForest.leglessGhosts_mapLegs h.2⟩
end

/-! ## Re-rooting -/

theorem CForest.leglessGhostsF_ofList : ∀ {L : List CTree}, (∀ x ∈ L, x.LeglessGhosts) →
    (CForest.ofList L).LeglessGhostsF
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, CForest.leglessGhostsF_ofList fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem CForest.fades_of_ofList : ∀ {L : List CTree}, (CForest.ofList L).FadesF → ∀ x ∈ L, x.Fades
  | [], _, x, hx => by simp at hx
  | y :: L, h, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact CForest.fades_of_ofList h.2 x hx

theorem CForest.leglessGhosts_toList : ∀ {cs : CForest}, cs.LeglessGhostsF → ∀ x ∈ cs.toList, x.LeglessGhosts
  | .nil, _, x, hx => by simp [CForest.toList] at hx
  | .cons t rest, h, x, hx => by
    simp only [CForest.toList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact CForest.leglessGhosts_toList h.2 x hx

mutual
/-- **Re-rooting with a tree that does not fade attached at the old root leg keeps legless ghosts.** -/
theorem CTree.leglessGhosts_rerootIn (k : ℕ) : ∀ (t H : CTree), t.LeglessGhosts → H.LeglessGhosts → ¬ H.Fades →
    (t.rerootIn k H).LeglessGhosts
  | .copy cs, H, h, hH, hf => CForest.leglessGhosts_rerootIn k cs H [] h hH hf (fun _ hp => by simp at hp)
  | .strip W a b c, H, h, hH, hf => by
    show (c.rerootIn k (.strip (WordNode.dualWord W) b a H)).LeglessGhosts
    exact CTree.leglessGhosts_rerootIn k c _ h.2 ⟨fun h' => absurd h' hf, hH⟩ hf
  | .decoder _ _, _, _, hH, _ => hH
  | .leaf _, _, _, hH, _ => hH

theorem CForest.leglessGhosts_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree), cs.LeglessGhostsF →
    H.LeglessGhosts → ¬ H.Fades → (∀ p ∈ pre, p.LeglessGhosts) → (cs.rerootIn k H pre).LeglessGhosts
  | .nil, _, _, _, hH, _, _ => hH
  | .cons t rest, H, pre, h, hH, hf, hp => by
    unfold CForest.rerootIn
    split
    · refine CTree.leglessGhosts_rerootIn k t _ h.1 (CForest.leglessGhostsF_ofList fun x hx => ?_) (fun h' => ?_)
      · simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hx
        rcases hx with hx | rfl | hx
        · exact CForest.leglessGhosts_toList h.2 x hx
        · exact hH
        · exact hp x hx
      · exact hf (CForest.fades_of_ofList h' H (by simp))
    · exact CForest.leglessGhosts_rerootIn k rest H (t :: pre) h.2 hH hf fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h.1
        · exact hp x hx
end

mutual
/-- **Re-rooting with a tree that does not fade attached at the old root leg gives a tree that does not fade.** -/
theorem CTree.not_fades_rerootIn (k : ℕ) : ∀ (t H : CTree), ¬ H.Fades → ¬ (t.rerootIn k H).Fades
  | .copy cs, H, hf => CForest.not_fades_rerootIn k cs H [] hf
  | .strip W a b c, H, hf => CTree.not_fades_rerootIn k c (.strip (WordNode.dualWord W) b a H) hf
  | .decoder _ _, _, hf => hf
  | .leaf _, _, hf => hf

theorem CForest.not_fades_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree), ¬ H.Fades →
    ¬ (cs.rerootIn k H pre).Fades
  | .nil, _, _, hf => hf
  | .cons t rest, H, pre, hf => by
    unfold CForest.rerootIn
    split
    · exact CTree.not_fades_rerootIn k t _ fun h' => hf (CForest.fades_of_ofList h' H (by simp))
    · exact CForest.not_fades_rerootIn k rest H (t :: pre) hf
end

/-! ## Cleaning -/

theorem CForest.fades_collapse (fs : CForest) : fs.collapse.Fades ↔ fs.FadesF := by
  unfold CForest.collapse
  split
  · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · exact Iff.rfl

mutual
/-- A tree fades when its cleaned tree does. -/
theorem CTree.fades_of_fades_clean : ∀ {t : CTree}, t.clean.Fades → t.Fades
  | .copy cs, h => by
    rw [CTree.clean_copy, CForest.fades_collapse] at h
    exact CForest.fades_of_fades_clean (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.clean] at h
    split at h
    · exact CTree.fades_of_fades_clean (t := c) h
    · exact CTree.fades_of_fades_clean (t := c) h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.fades_of_fades_clean : ∀ {cs : CForest}, cs.clean.FadesF → cs.FadesF
  | .nil, h => h
  | .cons t rest, h => by
    simp only [CForest.clean] at h
    split at h
    · rename_i he
      have ht : t.clean.Fades := by rw [CTree.eq_of_isEmptyCopy he]; trivial
      exact ⟨CTree.fades_of_fades_clean ht, CForest.fades_of_fades_clean h⟩
    · exact ⟨CTree.fades_of_fades_clean h.1, CForest.fades_of_fades_clean h.2⟩
end

mutual
/-- The cleaned tree of a tree that fades fades. -/
theorem CTree.fades_clean : ∀ {t : CTree}, t.Fades → t.clean.Fades
  | .copy cs, h => by
    rw [CTree.clean_copy, CForest.fades_collapse]
    exact CForest.fades_clean (cs := cs) h
  | .strip W a b c, h => by
    simp only [CTree.clean]
    split
    · exact CTree.fades_clean (t := c) h
    · exact CTree.fades_clean (t := c) h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.fades_clean : ∀ {cs : CForest}, cs.FadesF → cs.clean.FadesF
  | .nil, h => h
  | .cons t rest, h => by
    simp only [CForest.clean]
    split
    · exact CForest.fades_clean h.2
    · exact ⟨CTree.fades_clean h.1, CForest.fades_clean h.2⟩
end

/-! ## A lifted record re-rooted -/

section Reroot

variable {D : Type} [DecidableEq D]

/-- **A record re-rooted, its marks made trivial**: legless ghosts when its tree with the marks made trivial has no
ghost strip; when the new root is another dart, the tree does not fade; otherwise the tree is kept. -/
theorem reroot_stripMarks_legless (cname : D → ℕ) (r₀ y : D) (ds : List D) (T : CTree)
    (hN : T.stripMarks.NoGhostStrip) (hk : y ∈ ds → cname y ∈ T.leaves) (hk₁ : markOne ≠ cname y)
    (hk₂ : markTwo ≠ cname y) (hr₁ : cname r₀ ≠ markOne) (hr₂ : cname r₀ ≠ markTwo) :
    (VRec.reroot cname ⟨r₀, ds, T⟩ y).tree.stripMarks.LeglessGhosts ∧
      (y ∈ ds → ¬ (VRec.reroot cname ⟨r₀, ds, T⟩ y).tree.stripMarks.Fades) ∧
      (y ∉ ds → (VRec.reroot cname ⟨r₀, ds, T⟩ y).tree = T) := by
  have hleaf : (CTree.leaf (cname r₀)).stripMarks = .leaf (cname r₀) := by
    simp only [CTree.stripMarks, CTree.substAt, if_neg hr₁, if_neg hr₂]
  have hLG := CTree.leglessGhosts_of_noGhostStrip hN
  by_cases hy : y ∈ ds
  · have e : (VRec.reroot cname ⟨r₀, ds, T⟩ y).tree.stripMarks =
        T.stripMarks.rerootIn (cname y) (.leaf (cname r₀)) := by
      unfold VRec.reroot
      rw [if_pos hy]
      show (T.rerootIn (cname y) (.leaf (cname r₀))).stripMarks = _
      rw [CTree.stripMarks_rerootIn _ hk₁ hk₂ _ _ (hk hy), hleaf]
    have hnf : ¬ (CTree.leaf (cname r₀)).Fades := fun h => by simp [CTree.Fades] at h
    rw [e]
    exact ⟨CTree.leglessGhosts_rerootIn _ _ _ hLG trivial hnf, fun _ => CTree.not_fades_rerootIn _ _ _ hnf,
      fun h => absurd hy h⟩
  · have e : VRec.reroot cname ⟨r₀, ds, T⟩ y = ⟨r₀, ds, T⟩ := by
      unfold VRec.reroot; rw [if_neg hy]
    rw [e]
    exact ⟨hLG, fun h => absurd h hy, fun _ => rfl⟩

end Reroot

end SymPlGH.Decision.Even.Open

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]
  {r : Record} {nm : Naming} {d : ℕ} {st : OState Dt}

/-- The trees of a fringe without ghosts have legless ghosts. -/
theorem leglessGhosts_of_fringe {L : List (Bool × CTree)} (h : L.any fringeHasGhost = false) :
    ∀ f ∈ L, f.2.LeglessGhosts := fun f hf => by
  have : fringeHasGhost f = false := by
    by_contra hc
    have : L.any fringeHasGhost = true := List.any_eq_true.mpr ⟨f, hf, by simpa using hc⟩
    rw [h] at this; exact absurd this (by decide)
  simp only [fringeHasGhost, Bool.or_eq_false_iff] at this
  exact CTree.leglessGhosts_of_noGhost this.2 this.1

/-- **A lifted record of a clean state re-rooted at a black corner, its marks made trivial**: legless ghosts; when
the new root is another dart the tree does not fade; when it is the old root and the tree fades, the old tree is an
empty equality tensor. -/
theorem lifted_reroot_legless (hu : UInv Kt letters decs PM st) (hc : st.Clean) {c : Dt} (hcw : st.black c = false)
    {u : VRec Dt} (hu' : u ∈ st.verts) {y : Dt} (hyu : y ∈ u.root :: u.ds) (hy : st.black y = true) :
    ((if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).reroot st.cname y).tree.stripMarks.LeglessGhosts ∧
      (u.root ≠ y →
        ¬ ((if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).reroot st.cname y).tree.stripMarks.Fades) ∧
      (u.root = y →
        ((if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u).reroot st.cname y).tree.stripMarks.Fades →
        u.tree = .copy .nil) := by
  have hm₁ : markOne ∉ u.tree.leaves := fun h => (UInv.leaf_ne_mark hu hu' h).1 rfl
  have hm₂ : markTwo ∉ u.tree.leaves := fun h => (UInv.leaf_ne_mark hu hu' h).2 rfl
  have hcl : st.black (st.S.left c) = true := by
    unfold OState.black at hcw ⊢
    rw [st.C.colour_at_next_vertex, hcw]; rfl
  obtain ⟨hc₁, hc₂⟩ := hu.cname_mark _ hcl
  have hrootb : st.black u.root = true := hu.records.rootBlack (u.root, u.ds) (List.mem_map_of_mem hu')
  obtain ⟨hr₁, hr₂⟩ := hu.cname_mark _ hrootb
  obtain ⟨hy₁, hy₂⟩ := hu.cname_mark y hy
  have hnd : (u.root :: u.ds).Nodup := (hu.records.vertCycle (u.root, u.ds) (List.mem_map_of_mem hu')).2.1
  set T : CTree := if c ∈ u.ds then st.liftTree u c else u.tree with hT
  have hv : (if c ∈ u.ds then (⟨u.root, u.ds, st.liftTree u c⟩ : VRec Dt) else u) = ⟨u.root, u.ds, T⟩ := by
    rw [hT]; split_ifs <;> rfl
  have hN : T.stripMarks.NoGhostStrip := by
    rw [hT]
    split_ifs
    · exact noGhostStrip_liftStrip st u c hm₁ hm₂ hc₁ hc₂ (hc.2 u hu')
    · rw [CTree.stripMarks_of_not hm₁ hm₂]; exact hc.2 u hu'
  have hC : T.stripMarks.clean = u.tree.clean := by
    rw [hT]
    by_cases hcu : c ∈ u.ds
    · simpa [hcu] using OState.lifted_clean st u c hm₁ hm₂ hc₁ hc₂ true
    · simpa [hcu] using OState.lifted_clean st u c hm₁ hm₂ hc₁ hc₂ false
  have hk : y ∈ u.ds → st.cname y ∈ T.leaves := fun hyd => by
    have hk : st.cname y ∈ u.tree.leaves := by
      rw [CTree.leaves_eq_items, hu.items u hu']
      refine List.mem_filterMap.mpr ⟨Sum.inr (st.cname y), List.mem_flatten.mpr
        ⟨_, List.mem_map_of_mem hyd, by simp [OState.cornerItems, hy]⟩, rfl⟩
    rw [hT]
    split_ifs
    · exact st.mem_leaves_liftTree u c hk
    · exact hk
  obtain ⟨h₁, h₂, h₃⟩ := reroot_stripMarks_legless st.cname u.root y u.ds T hN hk (Ne.symm hy₁) (Ne.symm hy₂) hr₁ hr₂
  rw [hv]
  refine ⟨h₁, fun hne => h₂ ?_, fun he hf => ?_⟩
  · rcases List.mem_cons.mp hyu with h | h
    · exact absurd h.symm hne
    · exact h
  · have hyd : y ∉ u.ds := fun h => (List.nodup_cons.mp hnd).1 (he ▸ h)
    rw [h₃ hyd] at hf
    have hf' : u.tree.clean.Fades := by rw [← hC]; exact CTree.fades_clean hf
    exact CTree.eq_nil_of_fades (hc.2 u hu') (hc.1.1 u hu') (CTree.fades_of_fades_clean hf')

/-- **After the contraction of a clean state at a dart whose first neighbour does not stand for an empty equality
tensor, the ghosts are legless.** -/
theorem M2Run.next_leglessGhosts (hu : UInv Kt letters decs PM st) (hc : st.Clean)
    (R : M2Run Kt K letters decs PM r nm d st) (hlive : r.m2Tx d ≠ .equality .nil) : R.next.LeglessGhosts := by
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
      have hX : ¬ ((st.liftAt R.c).m2X R.x₀).tree.stripMarks.Fades := by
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
      refine ⟨⟨fun hf => absurd hf hX, ?_⟩, ?_, trivial⟩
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

end SymPlGH.Paper.Section14Record
