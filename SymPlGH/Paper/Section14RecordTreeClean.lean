module

public import SymPlGH.Decision.Even.Open.StateInv

/-!
# Trees of the diagram without empty equality tensors (Lemma 14.23)

A strip through the empty word with no legs is dropped as well (its value at a colour below `q` is the value of its
subtree). The moves of the open state may leave equality tensors with no further legs (`copy nil`, for instance where a mark
leaf was made trivial) and equality tensors with one further leg. Neither changes a value. `CTree.clean` removes them
from the bottom up: a child of an equality tensor that cleans to an empty equality tensor is dropped, and an equality
tensor with one further leg is that leg. Cleaning keeps the contour, the legs, the leaves, the word and the value of
a tree (`CTree.items_clean`, `CTree.legs_clean`, `CTree.leaves_clean`, `CTree.word_clean`, and `CTree.val_clean` at
the colours below `q`), its
well-formedness and its decoders; it acts on a strip through its subtree and on an equality tensor through its
children (`CTree.clean_strip`, `CTree.clean_copy`), and cleaning twice is cleaning once (`CTree.clean_clean`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- An empty equality tensor. -/
def CTree.isEmptyCopy : CTree → Bool
  | .copy .nil => true
  | _ => false

/-- An equality tensor with the given further legs, one further leg being that leg. -/
def CForest.collapse : CForest → CTree
  | .cons t .nil => t
  | cs => .copy cs

mutual
/-- **The tree without empty equality tensors, without equality tensors with one further leg and without strips
through the empty word with no legs.** -/
def CTree.clean : CTree → CTree
  | .copy cs => cs.clean.collapse
  | .strip W a b c => if W = [] ∧ a = [] ∧ b = [] then c.clean else .strip W a b c.clean
  | .decoder d a => .decoder d a
  | .leaf k => .leaf k

/-- The forest with every child cleaned and the empty equality tensors among them dropped. -/
def CForest.clean : CForest → CForest
  | .nil => .nil
  | .cons t rest => if t.clean.isEmptyCopy then rest.clean else .cons t.clean rest.clean
end

theorem CTree.clean_strip {W : Word} {a b : List ℕ} (c : CTree) (h : ¬ (W = [] ∧ a = [] ∧ b = [])) :
    (CTree.strip W a b c).clean = .strip W a b c.clean := by
  simp only [CTree.clean, h, if_false]

theorem CTree.clean_strip_nil (c : CTree) : (CTree.strip [] [] [] c).clean = c.clean := by
  simp [CTree.clean]

theorem CTree.clean_copy (cs : CForest) : (CTree.copy cs).clean = cs.clean.collapse := rfl

theorem CTree.eq_of_isEmptyCopy {t : CTree} (h : t.isEmptyCopy = true) : t = .copy .nil := by
  match t, h with
  | .copy .nil, _ => rfl

/-! ## What cleaning keeps -/

variable (K : StrandKit)

theorem CForest.collapse_items (cs : CForest) : cs.collapse.items = cs.items := by
  unfold CForest.collapse
  split <;> simp [CTree.items, CForest.items]

theorem CForest.collapse_legs (cs : CForest) : cs.collapse.legs = cs.legs := by
  unfold CForest.collapse
  split <;> simp [CTree.legs, CForest.legs]

theorem CForest.collapse_leaves (cs : CForest) : cs.collapse.leaves = cs.leaves := by
  unfold CForest.collapse
  split <;> simp [CTree.leaves, CForest.leaves]

theorem CForest.collapse_word (cs : CForest) : cs.collapse.word K = cs.word K := by
  unfold CForest.collapse
  split <;> simp [CTree.word, CForest.word]

theorem CForest.collapse_val (cs : CForest) (p : ℕ) (κ ℓ : ℕ → ℕ) :
    cs.collapse.val K p κ ℓ = cs.val K p κ ℓ := by
  unfold CForest.collapse
  split <;> simp [CTree.val, CForest.val]

mutual
theorem CTree.items_clean : ∀ t : CTree, t.clean.items = t.items
  | .copy cs => by rw [CTree.clean_copy, CForest.collapse_items, CForest.items_clean cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.items_clean c]; simp [CTree.items]
    · simp only [CTree.clean_strip c h, CTree.items, CTree.items_clean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.items_clean : ∀ cs : CForest, cs.clean.items = cs.items
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.items_clean rest, CForest.items, ← CTree.items_clean t, CTree.eq_of_isEmptyCopy h]
      rfl
    · simp only [CForest.items, CTree.items_clean t, CForest.items_clean rest]
end

mutual
theorem CTree.legs_clean : ∀ t : CTree, t.clean.legs = t.legs
  | .copy cs => by rw [CTree.clean_copy, CForest.collapse_legs, CForest.legs_clean cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.legs_clean c]; simp [CTree.legs]
    · simp only [CTree.clean_strip c h, CTree.legs, CTree.legs_clean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.legs_clean : ∀ cs : CForest, cs.clean.legs = cs.legs
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.legs_clean rest, CForest.legs, ← CTree.legs_clean t, CTree.eq_of_isEmptyCopy h]
      rfl
    · simp only [CForest.legs, CTree.legs_clean t, CForest.legs_clean rest]
end

mutual
theorem CTree.leaves_clean : ∀ t : CTree, t.clean.leaves = t.leaves
  | .copy cs => by rw [CTree.clean_copy, CForest.collapse_leaves, CForest.leaves_clean cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.leaves_clean c]; rfl
    · simp only [CTree.clean_strip c h, CTree.leaves, CTree.leaves_clean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.leaves_clean : ∀ cs : CForest, cs.clean.leaves = cs.leaves
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.leaves_clean rest, CForest.leaves, ← CTree.leaves_clean t, CTree.eq_of_isEmptyCopy h]
      rfl
    · simp only [CForest.leaves, CTree.leaves_clean t, CForest.leaves_clean rest]
end

mutual
theorem CTree.word_clean : ∀ t : CTree, t.clean.word K = t.word K
  | .copy cs => by rw [CTree.clean_copy, CForest.collapse_word, CForest.word_clean cs]; rfl
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.word_clean c]; simp [CTree.word, WordNode.dualWord]
    · simp only [CTree.clean_strip c h, CTree.word, CTree.word_clean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.word_clean : ∀ cs : CForest, cs.clean.word K = cs.word K
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.word_clean rest, CForest.word, ← CTree.word_clean t, CTree.eq_of_isEmptyCopy h]
      rfl
    · simp only [CForest.word, CTree.word_clean t, CForest.word_clean rest]
end

mutual
/-- Cleaning keeps the value at every colour of the root below `q`. -/
theorem CTree.val_clean : ∀ (t : CTree) (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ), t.clean.val K p κ ℓ = t.val K p κ ℓ
  | .copy cs, p, hp, κ, ℓ => by
    rw [CTree.clean_copy, CForest.collapse_val, CForest.val_clean cs p hp]; rfl
  | .strip W a b c, p, hp, κ, ℓ => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.val_clean c p hp]
      simp only [CTree.val, List.map_nil, List.reverse_nil, wordBlock]
      rw [Finset.sum_eq_single ⟨p, hp⟩ (fun i _ hi => by
        have : p ≠ i.val := fun e => hi (Fin.ext e.symm)
        simp [this]) (by simp)]
      simp
    · simp only [CTree.clean_strip c h, CTree.val]
      exact Finset.sum_congr rfl fun i _ => by rw [CTree.val_clean c i.val i.isLt]
  | .decoder _ _, _, _, _, _ => rfl
  | .leaf _, _, _, _, _ => rfl

/-- Cleaning keeps the value of a forest at every colour below `q`. -/
theorem CForest.val_clean : ∀ (cs : CForest) (p : ℕ), p < K.q → ∀ (κ ℓ : ℕ → ℕ),
    cs.clean.val K p κ ℓ = cs.val K p κ ℓ
  | .nil, _, _, _, _ => rfl
  | .cons t rest, p, hp, κ, ℓ => by
    simp only [CForest.clean]
    split_ifs with h
    · rw [CForest.val_clean rest p hp, CForest.val, ← CTree.val_clean t p hp, CTree.eq_of_isEmptyCopy h]
      simp [CTree.val, CForest.val]
    · simp only [CForest.val, CTree.val_clean t p hp, CForest.val_clean rest p hp]
end

theorem CForest.collapse_WF (letters : List ℕ) (cs : CForest) (h : cs.WF K letters) :
    cs.collapse.WF K letters := by
  unfold CForest.collapse
  split
  · exact h.1
  · exact h

theorem CForest.collapse_DecsIn (ds : List ℕ) (cs : CForest) (h : cs.DecsIn ds) : cs.collapse.DecsIn ds := by
  unfold CForest.collapse
  split
  · exact h.1
  · exact h

mutual
theorem CTree.WF_clean (letters : List ℕ) : ∀ t : CTree, t.WF K letters → t.clean.WF K letters
  | .copy cs, h => CForest.collapse_WF K letters _ (CForest.WF_clean letters cs h)
  | .strip W a b c, h => by
    by_cases hw : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := hw
      rw [CTree.clean_strip_nil]; exact CTree.WF_clean letters c h.2.2.2
    · rw [CTree.clean_strip c hw]; exact ⟨h.1, h.2.1, h.2.2.1, CTree.WF_clean letters c h.2.2.2⟩
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.WF_clean (letters : List ℕ) : ∀ cs : CForest, cs.WF K letters → cs.clean.WF K letters
  | .nil, _ => trivial
  | .cons t rest, h => by
    simp only [CForest.clean]
    split_ifs
    · exact CForest.WF_clean letters rest h.2
    · exact ⟨CTree.WF_clean letters t h.1, CForest.WF_clean letters rest h.2⟩
end

mutual
theorem CTree.DecsIn_clean (ds : List ℕ) : ∀ t : CTree, t.DecsIn ds → t.clean.DecsIn ds
  | .copy cs, h => CForest.collapse_DecsIn _ _ (CForest.DecsIn_clean ds cs h)
  | .strip W a b c, h => by
    by_cases hw : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := hw
      rw [CTree.clean_strip_nil]; exact CTree.DecsIn_clean ds c h
    · rw [CTree.clean_strip c hw]; exact CTree.DecsIn_clean ds c h
  | .decoder _ _, h => h
  | .leaf _, h => h

theorem CForest.DecsIn_clean (ds : List ℕ) : ∀ cs : CForest, cs.DecsIn ds → cs.clean.DecsIn ds
  | .nil, _ => trivial
  | .cons t rest, h => by
    simp only [CForest.clean]
    split_ifs
    · exact CForest.DecsIn_clean ds rest h.2
    · exact ⟨CTree.DecsIn_clean ds t h.1, CForest.DecsIn_clean ds rest h.2⟩
end

mutual
/-- **Cleaning twice is cleaning once.** -/
theorem CTree.clean_clean : ∀ t : CTree, t.clean.clean = t.clean
  | .copy cs => by
    rw [CTree.clean_copy]
    have h := CForest.clean_clean cs
    unfold CForest.collapse
    split
    · next u hu =>
      have := CForest.clean_cons_child cs u .nil hu
      exact this
    · next hne => rw [CTree.clean_copy, h]; unfold CForest.collapse; split <;> simp_all
  | .strip W a b c => by
    by_cases h : W = [] ∧ a = [] ∧ b = []
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [CTree.clean_strip_nil, CTree.clean_clean c]
    · rw [CTree.clean_strip c h, CTree.clean_strip _ h, CTree.clean_clean c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.clean_clean : ∀ cs : CForest, cs.clean.clean = cs.clean
  | .nil => rfl
  | .cons t rest => by
    simp only [CForest.clean]
    split_ifs with h
    · exact CForest.clean_clean rest
    · simp only [CForest.clean, CTree.clean_clean t, h, CForest.clean_clean rest, Bool.false_eq_true, ite_false]

/-- A child of a cleaned forest is clean. -/
theorem CForest.clean_cons_child : ∀ (cs : CForest) (u : CTree) (rest : CForest), cs.clean = .cons u rest →
    u.clean = u
  | .nil, _, _, h => by simp [CForest.clean] at h
  | .cons t more, u, rest, h => by
    simp only [CForest.clean] at h
    split_ifs at h with ht
    · exact CForest.clean_cons_child more u rest h
    · injection h with h₁ _
      rw [← h₁, CTree.clean_clean t]
end

end SymPlGH.Decision.Even.Open
