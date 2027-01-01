module

public import SymPlGH.Paper.Section14RecordMoveWBBareSpec

/-!
# Re-rooting keeps agreeing trees agreeing (Theorem 14.10, clearing)

Two well-formed trees of one strand with the same contour, the same word and the same values below `q` stay so when
both are re-rooted at a leaf `k` that occurs once (`rerootIn_agree`): the contour of the re-rooted tree is the old
contour rotated to the leaf (`CTree.items_rerootIn`), its word likewise (`CTree.word_rerootIn`), and its value is the
old value summed against the attached tree (`CTree.val_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- A list split at an element that occurs in neither first part splits the same way. -/
theorem split_unique {α : Type} {x : α} :
    ∀ {P Q P' Q' : List α}, P ++ x :: Q = P' ++ x :: Q' → x ∉ P → x ∉ P' → P = P' ∧ Q = Q'
  | [], Q, [], Q', h, _, _ => by simpa using h
  | [], Q, y :: P', Q', h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | y :: P, Q, [], Q', h, hP, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hP
  | y :: P, Q, z :: P', Q', h, hP, hP' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e₁, e₂⟩ := split_unique h.2 (fun hm => hP (List.mem_cons_of_mem _ hm))
      (fun hm => hP' (List.mem_cons_of_mem _ hm))
    exact ⟨by rw [h.1, e₁], e₂⟩

theorem not_mem_prefix_of_nodup {t : CTree} {k : ℕ} {P Q : List Decision.Even.Open.Item} (h : t.items = P ++ (Sum.inr k : Decision.Even.Open.Item) :: Q)
    (hn : t.leaves.Nodup) : (Sum.inr k : Decision.Even.Open.Item) ∉ P := by
  intro hm
  rw [CTree.leaves_eq_items, h, List.filterMap_append, List.filterMap_cons] at hn
  simp only [Sum.getRight?_inr] at hn
  have hk : k ∈ P.filterMap Sum.getRight? := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  exact (List.nodup_append.mp hn).2.2 k hk k List.mem_cons_self rfl

/-- **Re-rooting at a leaf keeps two agreeing well-formed trees agreeing**, at one strand. -/
theorem rerootIn_agree (K : StrandKit) (letters : List ℕ)
    (mate : ∀ x : Letter, x.1 ∈ letters → ∀ j i a b, K.pass (x.1, !x.2) j i a b = K.pass x i j b a) {t t' : CTree} (k : ℕ) (H : CTree) (hH : k ∉ H.leaves)
    (hw : t.WF K letters) (hw' : t'.WF K letters) (hk : k ∈ t.leaves) (hn : t.leaves.Nodup)
    (hi : t.items = t'.items) (hwd : t.word K = t'.word K)
    (hv : ∀ p, p < K.q → ∀ κ ℓ : ℕ → ℕ, t.val K p κ ℓ = t'.val K p κ ℓ) :
    (t.rerootIn k H).items = (t'.rerootIn k H).items ∧ (t.rerootIn k H).word K = (t'.rerootIn k H).word K ∧
      ∀ c, c < K.q → ∀ κ ℓ : ℕ → ℕ, (t.rerootIn k H).val K c κ ℓ = (t'.rerootIn k H).val K c κ ℓ := by
  have hl : t.leaves = t'.leaves := by rw [CTree.leaves_eq_items, CTree.leaves_eq_items, hi]
  have hk' : k ∈ t'.leaves := hl ▸ hk
  have hn' : t'.leaves.Nodup := hl ▸ hn
  obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CTree.word_rerootIn K k t H hw hk
  obtain ⟨P', Q', WP', WQ', e₁', e₂', e₃', e₄', e₅'⟩ := CTree.word_rerootIn K k t' H hw' hk'
  obtain ⟨hP, hQ⟩ := split_unique (e₁.symm.trans (hi.trans e₁')) (not_mem_prefix_of_nodup e₁ hn)
    (not_mem_prefix_of_nodup e₁' hn')
  subst hP hQ
  have hWP : WP = WP' := by
    have h₁ : (WP ++ WQ).take WP.length = WP := List.take_left' rfl
    have h₂ : (WP' ++ WQ').take WP'.length = WP' := List.take_left' rfl
    rw [← h₁, ← h₂, ← e₃, ← e₃', hwd, ← e₅, ← e₅']
  have hWQ : WQ = WQ' := by
    have := e₃.symm.trans (hwd.trans e₃')
    rw [hWP] at this
    exact List.append_cancel_left this
  refine ⟨by rw [e₂, e₂'], by rw [e₄, e₄', hWP, hWQ], fun c hc κ ℓ => ?_⟩
  rw [CTree.val_rerootIn mate k H hH t hw hk hn c hc κ ℓ, CTree.val_rerootIn mate k H hH t' hw' hk' hn' c hc κ ℓ]
  exact Finset.sum_congr rfl fun p _ => by rw [hv p.val p.isLt]

end SymPlGH.Paper.Section14Record
