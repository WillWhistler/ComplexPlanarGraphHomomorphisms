module

public import SymPlGH.Paper.Section14RecordNormRecWords
public import SymPlGH.Paper.Section14OpenUnmarkedGhosts

/-!
# Trees of the state without ghosts have no legs that end nowhere (proof of Lemma 14.23, `Trees`)

A tree of the diagram without a leaf and a decoder is a ghost or holds one (`CTree.ghost_of_not_live`). So a tree of
the state that holds no ghost, and has a leaf or a decoder, has a leaf or a decoder below every strip and in every
further leg of a COPY vertex (`CTree.AllLive`), and so does its cleaned tree (`CTree.allLive_clean`), which then has
no strip on a leg that ends nowhere (`CTree.clearDead_of_allLive`). A tree of a record with the structure of such a
tree has a leaf below every crossing (`RTree.stubFree_of_merged`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Cleaning keeps a leaf or a decoder -/

theorem CForest.live_collapse_norm (F : CForest) : CTree.live F.collapse = CForest.live F := by
  match F with
  | .nil => rfl
  | .cons t .nil => simp [CForest.collapse, CForest.live]
  | .cons t (.cons u r) => rfl

mutual
theorem CTree.live_clean_norm : ∀ T : CTree, CTree.live T.clean = CTree.live T
  | .copy cs => by rw [CTree.clean_copy, CForest.live_collapse_norm, CForest.live_clean_norm cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.live_clean_norm c]; rfl
    · rw [CTree.clean_strip c h]; simp only [CTree.live, CTree.live_clean_norm c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.live_clean_norm : ∀ cs : CForest, CForest.live cs.clean = CForest.live cs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · have e := CTree.eq_of_isEmptyCopy h
      have ht : CTree.live t = false := by rw [← CTree.live_clean_norm t, e]; rfl
      simp only [CForest.live, ht, Bool.false_or, CForest.live_clean_norm rest]
    · simp only [CForest.live, CTree.live_clean_norm t, CForest.live_clean_norm rest]
end

/-! ## A leaf or a decoder everywhere -/

mutual
/-- **A leaf or a decoder below every strip and in every further leg of a COPY vertex.** -/
def CTree.AllLive : CTree → Prop
  | .copy cs => CForest.AllLive cs
  | .strip _ _ _ c => CTree.live c = true ∧ CTree.AllLive c
  | .decoder _ _ => True
  | .leaf _ => True

/-- A leaf or a decoder in every tree of a forest, and everywhere below. -/
def CForest.AllLive : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.live t = true ∧ CTree.AllLive t ∧ CForest.AllLive rest
end

theorem CForest.allLive_collapse : ∀ F : CForest, CForest.AllLive F → CTree.AllLive F.collapse
  | .nil, h => h
  | .cons _ .nil, h => h.2.1
  | .cons _ (.cons _ _), h => h

mutual
theorem CTree.allLive_clean : ∀ T : CTree, CTree.AllLive T → CTree.AllLive T.clean
  | .copy cs, h => by
    rw [CTree.clean_copy]
    exact CForest.allLive_collapse _ (CForest.allLive_clean cs h)
  | .strip W a b c, h => by
    by_cases he : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := he
      rw [CTree.clean_strip_nil]
      exact CTree.allLive_clean c h.2
    · rw [CTree.clean_strip c he]
      exact ⟨by rw [CTree.live_clean_norm]; exact h.1, CTree.allLive_clean c h.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.allLive_clean : ∀ cs : CForest, CForest.AllLive cs → CForest.AllLive cs.clean
  | .nil, h => h
  | .cons t rest, h => by
    simp only [CForest.clean]
    split_ifs
    · exact CForest.allLive_clean rest h.2.2
    · exact ⟨by rw [CTree.live_clean_norm]; exact h.1, CTree.allLive_clean t h.2.1, CForest.allLive_clean rest h.2.2⟩
end

mutual
/-- **A tree with a leaf or a decoder everywhere has no strip on a leg that ends nowhere.** -/
theorem CTree.clearDead_of_allLive : ∀ T : CTree, CTree.AllLive T → CTree.clearDead T = T
  | .copy cs, h => by simp only [CTree.clearDead, CForest.clearDead_of_allLive cs h]
  | .strip W a b c, h => by simp only [CTree.clearDead, h.1, if_true, CTree.clearDead_of_allLive c h.2]
  | .decoder _ _, _ => rfl
  | .leaf _, _ => rfl

theorem CForest.clearDead_of_allLive : ∀ cs : CForest, CForest.AllLive cs → CForest.clearDead cs = cs
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.clearDead, CTree.clearDead_of_allLive t h.2.1, CForest.clearDead_of_allLive rest h.2.2]
end

/-! ## Ghosts -/

/-- **A tree without a leaf and a decoder is a ghost or holds one.** -/
theorem CTree.ghost_of_not_live : ∀ T : CTree, CTree.live T = false → T.isGhost = true ∨ T.hasGhost = true
  | .copy .nil, _ => .inl rfl
  | .copy (.cons t rest), h => by
    simp only [CTree.live, CForest.live, Bool.or_eq_false_iff] at h
    refine .inr ?_
    simp only [CTree.hasGhost, CForest.hasGhost_cons]
    rcases CTree.ghost_of_not_live t h.1 with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
  | .strip _ _ _ c, h => by
    simp only [CTree.live] at h
    simpa only [CTree.isGhost, CTree.hasGhost] using CTree.ghost_of_not_live c h
  | .decoder _ _, h => by simp [CTree.live] at h
  | .leaf _, h => by simp [CTree.live] at h

mutual
/-- **A tree with a leaf or a decoder that holds no ghost has a leaf or a decoder everywhere.** -/
theorem CTree.allLive_of_noGhost : ∀ T : CTree, CTree.live T = true → T.hasGhost = false → CTree.AllLive T
  | .copy cs, _, h => CForest.allLive_of_noGhost cs h
  | .strip _ _ _ c, hl, h => ⟨hl, CTree.allLive_of_noGhost c hl h⟩
  | .decoder _ _, _, _ => trivial
  | .leaf _, _, _ => trivial

theorem CForest.allLive_of_noGhost : ∀ cs : CForest, CForest.hasGhost cs = false → CForest.AllLive cs
  | .nil, _ => trivial
  | .cons t rest, h => by
    simp only [CForest.hasGhost, Bool.or_eq_false_iff] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have hl : CTree.live t = true := by
      by_contra hc
      rcases CTree.ghost_of_not_live t (by simpa using hc) with h' | h'
      · rw [h₁] at h'; cases h'
      · rw [h₂] at h'; cases h'
    exact ⟨hl, CTree.allLive_of_noGhost t hl h₂, CForest.allLive_of_noGhost rest h₃⟩
end

/-- A tree that is no ghost and holds none has a leaf or a decoder. -/
theorem CTree.live_of_noGhost_norm {T : CTree} (h₁ : T.isGhost = false) (h₂ : T.hasGhost = false) :
    CTree.live T = true := by
  by_contra hc
  rcases CTree.ghost_of_not_live T (by simpa using hc) with h | h
  · rw [h₁] at h; cases h
  · rw [h₂] at h; cases h

/-! ## Trees of a record with the structure of such a tree -/

mutual
/-- **A leaf or a decoder below every strip.** -/
def CTree.NoDead : CTree → Prop
  | .copy cs => CForest.NoDead cs
  | .strip _ _ _ c => CTree.live c = true ∧ CTree.NoDead c
  | .decoder _ _ => True
  | .leaf _ => True

/-- A leaf or a decoder below every strip of a forest. -/
def CForest.NoDead : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.NoDead t ∧ CForest.NoDead rest
end

theorem allLive_stackOn : ∀ (ps : StripStack) (C : CTree), ps ≠ [] → CTree.AllLive (stackOn ps C) →
    CTree.live C = true ∧ CTree.AllLive C
  | [], _, h, _ => absurd rfl h
  | [(W, a, b)], C, _, h => h
  | (W, a, b) :: x :: ps, C, _, h => allLive_stackOn (x :: ps) C (by simp) h.2

theorem allLive_forestApp : ∀ a b : CForest, CForest.AllLive a → CForest.AllLive b →
    CForest.AllLive (forestApp a b)
  | .nil, _, _, hb => hb
  | .cons t rest, b, ha, hb => ⟨ha.1, ha.2.1, allLive_forestApp rest b ha.2.2 hb⟩

mutual
theorem CTree.Merged.noDead : ∀ {x Y : CTree}, CTree.Merged x Y → CTree.AllLive Y → CTree.NoDead x
  | _, _, .leaf _, _ => trivial
  | _, _, .decoder _ _, _ => trivial
  | _, _, .strip ps c C hne _ hm, h => by
    obtain ⟨hl, hC⟩ := allLive_stackOn ps C hne h
    exact ⟨by rw [hm.live_eq]; exact hl, CTree.Merged.noDead hm hC⟩
  | _, _, .copy _ _ hF, h => CForest.MergedF.noDead hF h

theorem CForest.MergedF.noDead : ∀ {cs CS : CForest}, CForest.MergedF cs CS → CForest.AllLive CS → CForest.NoDead cs
  | _, _, .nil, _ => trivial
  | _, _, .cons _ _ _ _ hm hr, h => ⟨CTree.Merged.noDead hm h.2.1, CForest.MergedF.noDead hr h.2.2⟩
  | _, _, .splice _ inner rest _ hr, h => CForest.MergedF.noDead hr (allLive_forestApp inner rest h.2.1 h.2.2)
end

mutual
theorem RTree.stubFree_of_noDead (ws : WordProgram) (nm : Naming) :
    ∀ t : RTree, CTree.NoDead (t.toCTree ws nm) → t.StubFree
  | .equality cs, h => RForest.stubFree_of_noDead ws nm cs h
  | .crossing _ _ _ c, h => by
    simp only [RTree.toCTree, CTree.NoDead, RTree.live_toCTree] at h
    exact ⟨Nat.pos_of_ne_zero (by simpa using h.1), RTree.stubFree_of_noDead ws nm c h.2⟩
  | .readout _ _ _ _, _ => trivial
  | .corner _, _ => trivial

theorem RForest.stubFree_of_noDead (ws : WordProgram) (nm : Naming) :
    ∀ cs : RForest, CForest.NoDead (cs.toCForest ws nm) → cs.StubFree
  | .nil, _ => trivial
  | .cons t rest, h => ⟨RTree.stubFree_of_noDead ws nm t h.1, RForest.stubFree_of_noDead ws nm rest h.2⟩
end

/-- **A tree of a record with the structure of a cleaned tree with a leaf or a decoder everywhere has a leaf below
every crossing.** -/
theorem RTree.stubFree_of_merged {ws : WordProgram} {nm : Naming} {t : RTree} {Y : CTree}
    (hm : CTree.Merged (t.toCTree ws nm) Y) (h : CTree.AllLive Y) : t.StubFree :=
  RTree.stubFree_of_noDead ws nm t (hm.noDead h)

end SymPlGH.Paper.Section14Record
