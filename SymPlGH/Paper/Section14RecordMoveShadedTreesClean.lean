module

public import SymPlGH.Paper.Section14RecordNormMerged

/-!
# Cleaning, substitution and dead strips (Lemma 14.9, proof of Lemma 14.23)

The trees of the state after the shaded bigon are compared with those of the record through their cleaned trees with
the strips on legs that end nowhere removed (`CTree.clearDead`, then `CTree.clean`). This cleaned tree depends on
the tree only through its cleaned tree (`CTree.clean_clearDead_clean`), and the cleaned tree of a tree with a tree
in place of a leaf depends only on the two cleaned trees (`CTree.clean_substAt_clean`), also when the tree put in
cleans to an empty equality tensor. A tree without leaves and decoders has no strip left (`CTree.clean_clearDead_dead`).
Re-rooting and substitution keep a letter on every strip (`CTree.stripsFull_rerootIn`, `CTree.stripsFull_substAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Collapse and cleaning -/

theorem CForest.collapse_clean_eq (F : CForest) : F.collapse.clean = (CTree.copy F).clean := by
  match F with
  | .nil => rfl
  | .cons u .nil =>
    show u.clean = (CForest.clean (.cons u .nil)).collapse
    simp only [CForest.clean]
    split_ifs with h
    · rw [CTree.eq_of_isEmptyCopy h]; rfl
    · rfl
  | .cons _ (.cons _ _) => rfl

theorem CForest.collapse_substAt_sb (k : ℕ) (S : CTree) (cs : CForest) :
    cs.collapse.substAt k S = (cs.substAt k S).collapse := by
  match cs with
  | .nil => rfl
  | .cons t .nil => rfl
  | .cons t (.cons u rest) => rfl

/-! ## Substitution and cleaning -/

mutual
/-- **The cleaned tree with a tree in place of a leaf depends only on the two cleaned trees.** -/
theorem CTree.clean_substAt_clean (k : ℕ) (S : CTree) :
    ∀ t : CTree, (t.substAt k S).clean = (t.clean.substAt k S.clean).clean
  | .copy cs => by
    simp only [CTree.substAt, CTree.clean_copy]
    rw [CForest.collapse_substAt_sb, CForest.collapse_clean_eq, CTree.clean_copy,
      CForest.clean_substAt_clean k S cs]
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [CTree.substAt, CTree.clean_strip_nil]
      exact CTree.clean_substAt_clean k S c
    · simp only [CTree.substAt]
      rw [CTree.clean_strip _ h, CTree.clean_strip _ h, CTree.substAt, CTree.clean_strip _ h,
        CTree.clean_substAt_clean k S c]
  | .decoder _ _ => rfl
  | .leaf j => by
    by_cases h : j = k
    · subst h; simp [CTree.substAt, CTree.clean, CTree.clean_clean]
    · simp [CTree.substAt, CTree.clean, h]

theorem CForest.clean_substAt_clean (k : ℕ) (S : CTree) :
    ∀ cs : CForest, (cs.substAt k S).clean = (cs.clean.substAt k S.clean).clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.substAt, CForest.clean]
    rw [CTree.clean_substAt_clean k S t]
    by_cases ht : t.clean.isEmptyCopy = true
    · have e := CTree.eq_of_isEmptyCopy ht
      rw [if_pos ht, e]
      simp only [CTree.substAt, CForest.substAt, CForest.clean, CTree.clean_copy, CForest.collapse,
        CTree.isEmptyCopy, ite_true]
      exact CForest.clean_substAt_clean k S rest
    · rw [if_neg ht]
      simp only [CForest.substAt, CForest.clean]
      rw [CForest.clean_substAt_clean k S rest]
end

/-- **Trees that clean alike, with trees that clean alike in place of a leaf, clean alike.** -/
theorem CTree.clean_substAt_congr₂ (k : ℕ) {t t' S S' : CTree} (ht : t.clean = t'.clean) (hS : S.clean = S'.clean) :
    (t.substAt k S).clean = (t'.substAt k S').clean := by
  rw [CTree.clean_substAt_clean, CTree.clean_substAt_clean k S', ht, hS]

/-! ## Live trees and cleaning -/

theorem CForest.live_collapse (F : CForest) : CTree.live F.collapse = CForest.live F := by
  match F with
  | .nil => rfl
  | .cons u .nil => simp [CForest.collapse, CForest.live]
  | .cons _ (.cons _ _) => rfl

mutual
theorem CTree.live_clean : ∀ t : CTree, CTree.live t.clean = CTree.live t
  | .copy cs => by
    rw [CTree.clean_copy, CForest.live_collapse, CForest.live_clean cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.live_clean c]; rfl
    · rw [CTree.clean_strip _ h]
      simp only [CTree.live]
      exact CTree.live_clean c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.live_clean : ∀ cs : CForest, CForest.live cs.clean = CForest.live cs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.live_clean rest, CForest.live, ← CTree.live_clean t, CTree.eq_of_isEmptyCopy h]
      rfl
    · simp only [CForest.live, CTree.live_clean t, CForest.live_clean rest]
end

mutual
/-- **A tree without leaves and decoders cleans to an empty equality tensor** once its dead strips are removed. -/
theorem CTree.clean_clearDead_dead : ∀ t : CTree, CTree.live t = false →
    (CTree.clearDead t).clean = .copy .nil
  | .copy cs, h => by
    simp only [CTree.clearDead, CTree.clean_copy]
    rw [CForest.clean_clearDead_dead cs h]; rfl
  | .strip W a b c, h => by
    simp only [CTree.live] at h
    simp only [CTree.clearDead, h]
    rfl
  | .decoder _ _, h => by simp [CTree.live] at h
  | .leaf _, h => by simp [CTree.live] at h

theorem CForest.clean_clearDead_dead : ∀ cs : CForest, CForest.live cs = false →
    (CForest.clearDead cs).clean = .nil
  | .nil, _ => rfl
  | .cons t rest, h => by
    simp only [CForest.live, Bool.or_eq_false_iff] at h
    simp only [CForest.clearDead, CForest.clean]
    rw [CTree.clean_clearDead_dead t h.1]
    simp only [CTree.isEmptyCopy, ite_true]
    exact CForest.clean_clearDead_dead rest h.2
end

theorem CForest.clearDead_collapse_clean (F : CForest) :
    (CTree.clearDead F.collapse).clean = (CTree.copy (CForest.clearDead F)).clean := by
  match F with
  | .nil => rfl
  | .cons u .nil =>
    show (CTree.clearDead u).clean = (CForest.clean (.cons (CTree.clearDead u) .nil)).collapse
    simp only [CForest.clean]
    split_ifs with h
    · rw [CTree.eq_of_isEmptyCopy h]; rfl
    · rfl
  | .cons _ (.cons _ _) => rfl

mutual
/-- **The cleaned tree without dead strips depends only on the cleaned tree.** -/
theorem CTree.clean_clearDead_clean : ∀ t : CTree,
    (CTree.clearDead t.clean).clean = (CTree.clearDead t).clean
  | .copy cs => by
    rw [CTree.clean_copy, CForest.clearDead_collapse_clean]
    simp only [CTree.clearDead, CTree.clean_copy]
    rw [CForest.clean_clearDead_clean cs]
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.clean_clearDead_clean c]
      simp only [CTree.clearDead]
      split_ifs with hl
      · rw [CTree.clean_strip_nil]
      · rw [CTree.clean_clearDead_dead c (by simpa using hl)]; rfl
    · rw [CTree.clean_strip _ h]
      simp only [CTree.clearDead, CTree.live_clean]
      split_ifs with hl
      · rw [CTree.clean_strip _ h, CTree.clean_strip _ h, CTree.clean_clearDead_clean c]
      · rfl
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.clean_clearDead_clean : ∀ cs : CForest,
    (CForest.clearDead cs.clean).clean = (CForest.clearDead cs).clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · have hl : CTree.live t = false := by
        rw [← CTree.live_clean t, CTree.eq_of_isEmptyCopy h]; rfl
      simp only [CForest.clearDead, CForest.clean]
      rw [CTree.clean_clearDead_dead t hl, CForest.clean_clearDead_clean rest]
      simp only [CTree.isEmptyCopy, ite_true]
    · simp only [CForest.clearDead, CForest.clean]
      rw [CTree.clean_clearDead_clean t, CForest.clean_clearDead_clean rest]
end

/-- **Trees that clean alike clean alike without their dead strips.** -/
theorem CTree.clean_clearDead_congr {T U : CTree} (h : T.clean = U.clean) :
    (CTree.clearDead T).clean = (CTree.clearDead U).clean := by
  rw [← CTree.clean_clearDead_clean T, h, CTree.clean_clearDead_clean]

/-! ## A letter on every strip -/

theorem CForest.stripsFull_ofList : ∀ L : List CTree, (∀ t ∈ L, CTree.StripsFull t) →
    CForest.StripsFull (CForest.ofList L)
  | [], _ => trivial
  | t :: L, h => ⟨h t List.mem_cons_self, CForest.stripsFull_ofList L fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem CForest.stripsFull_toList : ∀ cs : CForest, CForest.StripsFull cs → ∀ t ∈ cs.toList, CTree.StripsFull t
  | .nil, _, t, ht => by simp [CForest.toList] at ht
  | .cons u rest, h, t, ht => by
    simp only [CForest.toList, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h.1
    · exact CForest.stripsFull_toList rest h.2 t ht

theorem stripsFull_dualWord {W : Word} {a b : List ℕ} (h : ¬ (W = [] ∧ a = [] ∧ b = [])) :
    ¬ (WordNode.dualWord W = [] ∧ b = [] ∧ a = []) := by
  rintro ⟨h₁, h₂, h₃⟩
  exact h ⟨by simpa [WordNode.dualWord] using h₁, h₃, h₂⟩

mutual
/-- **Re-rooting keeps a letter on every strip.** -/
theorem CTree.stripsFull_rerootIn (k : ℕ) : ∀ (X H : CTree), CTree.StripsFull X → CTree.StripsFull H →
    CTree.StripsFull (X.rerootIn k H)
  | .copy cs, H, hX, hH => CForest.stripsFull_rerootIn k cs H [] hX hH (by simp)
  | .strip W a b c, H, hX, hH => by
    simp only [CTree.rerootIn]
    exact CTree.stripsFull_rerootIn k c _ hX.2 ⟨stripsFull_dualWord hX.1, hH⟩
  | .decoder _ _, _, _, hH => hH
  | .leaf _, _, _, hH => hH

theorem CForest.stripsFull_rerootIn (k : ℕ) : ∀ (cs : CForest) (H : CTree) (pre : List CTree),
    CForest.StripsFull cs → CTree.StripsFull H → (∀ t ∈ pre, CTree.StripsFull t) →
    CTree.StripsFull (cs.rerootIn k H pre)
  | .nil, _, _, _, hH, _ => hH
  | .cons t rest, H, pre, hX, hH, hp => by
    simp only [CForest.rerootIn]
    split_ifs
    · refine CTree.stripsFull_rerootIn k t _ hX.1 (CForest.stripsFull_ofList _ fun u hu => ?_)
      simp only [List.mem_append, List.mem_cons, List.mem_reverse] at hu
      rcases hu with hu | rfl | hu
      · exact CForest.stripsFull_toList rest hX.2 u hu
      · exact hH
      · exact hp u hu
    · refine CForest.stripsFull_rerootIn k rest H (t :: pre) hX.2 hH fun u hu => ?_
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hX.1
      · exact hp u hu
end

mutual
/-- **A tree in place of a leaf keeps a letter on every strip.** -/
theorem CTree.stripsFull_substAt (k : ℕ) {S : CTree} (hS : CTree.StripsFull S) :
    ∀ t : CTree, CTree.StripsFull t → CTree.StripsFull (t.substAt k S)
  | .copy cs, h => CForest.stripsFull_substAt k hS cs h
  | .strip _ _ _ c, h => ⟨h.1, CTree.stripsFull_substAt k hS c h.2⟩
  | .decoder _ _, h => h
  | .leaf j, _ => by
    simp only [CTree.substAt]
    split_ifs
    · exact hS
    · trivial

theorem CForest.stripsFull_substAt (k : ℕ) {S : CTree} (hS : CTree.StripsFull S) :
    ∀ cs : CForest, CForest.StripsFull cs → CForest.StripsFull (cs.substAt k S)
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.stripsFull_substAt k hS t h.1, CForest.stripsFull_substAt k hS rest h.2⟩
end

mutual
/-- **Renaming the legs keeps a letter on every strip.** -/
theorem CTree.stripsFull_mapLegs (σ : ℕ → ℕ) : ∀ t : CTree, CTree.StripsFull t → CTree.StripsFull (t.mapLegs σ)
  | .copy cs, h => CForest.stripsFull_mapLegs σ cs h
  | .strip W a b c, h => ⟨fun ⟨h₁, h₂, h₃⟩ => h.1 ⟨h₁, by simpa using h₂, by simpa using h₃⟩,
      CTree.stripsFull_mapLegs σ c h.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.stripsFull_mapLegs (σ : ℕ → ℕ) : ∀ cs : CForest, CForest.StripsFull cs →
    CForest.StripsFull (cs.mapLegs σ)
  | .nil, h => h
  | .cons t rest, h => ⟨CTree.stripsFull_mapLegs σ t h.1, CForest.stripsFull_mapLegs σ rest h.2⟩
end

end SymPlGH.Paper.Section14Record
