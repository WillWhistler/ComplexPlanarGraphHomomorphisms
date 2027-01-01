module

public import SymPlGH.Paper.Section14RecordMoveM2InvChain

/-!
# The items of rotations, juxtapositions and closings of contents (proof of Lemma 14.23)

The content of the face beyond the leg of `P_z` after the move at an unshaded doubled leaf is written by a rotation,
a juxtaposition with the emitted vector, a closing along `U` and a rotation back. A node with items whose words are
the strings of its value (`Record.LegsAt`) gives such items to a rotation of it cut at an item boundary
(`legsAt_rotate`), to its juxtaposition with another (`legsAt_juxt`), and to its closing at an item boundary against
items that spell the string of a node of the program and its dual (`legsAt_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit}

/-- **The items of a node**: its source and target items, whose words are the strings of its value, all on the
program. -/
def Record.LegsAt (K : RecordKit) (r : Record) (i : ℕ) (src tgt : List Item) : Prop :=
  r.exprLegs K i = some (src, tgt) ∧ itemsWord r.program src = (nodeValue K r i).src ∧
    itemsWord r.program tgt = (nodeValue K r i).tgt ∧ ∀ it ∈ src ++ tgt, it.InProgram r.program

theorem itemsWord_append' (ws : WordProgram) (l₁ l₂ : List Item) :
    itemsWord ws (l₁ ++ l₂) = itemsWord ws l₁ ++ itemsWord ws l₂ := by
  simp [itemsWord]

/-- **The items of a rotation** of a vector, cut after `k` letters at an item boundary. -/
theorem legsAt_rotate {r : Record} {i a k : ℕ} (hi : i < r.exprs.length) (he : r.exprs[i] = .rotate a k)
    (ha : a < i) {tgt : List Item} (hl : r.LegsAt K a [] tgt) {s : List Item × List Item}
    (hs : splitItems r.program k tgt = some s) : r.LegsAt K i [] (s.2 ++ s.1) := by
  obtain ⟨hl, hsrc, htgt, hon⟩ := hl
  obtain ⟨hcut, hlen⟩ := splitItems_spec' r.program k tgt s hs
  have hv : nodeValue K r i = NVal.rotateOut k (nodeValue K r a) := by
    rw [nodeValue_eq K r i hi, he]; simp only [ENode.value, ha, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exprLegs_eq K r i hi, he]; simp only [ENode.legs, ha, ite_true, hl]; simp [hs]
  · rw [hv]; exact hsrc
  · rw [hv]
    show _ = (nodeValue K r a).tgt.drop k ++ (nodeValue K r a).tgt.take k
    rw [← htgt, hcut, itemsWord_append', itemsWord_append', List.drop_left' hlen, List.take_left' hlen]
  · intro it hit
    refine hon it (List.mem_append_right _ ?_)
    rw [hcut]
    simp only [List.nil_append, List.mem_append] at hit ⊢
    tauto

/-- **The items of a juxtaposition.** -/
theorem legsAt_juxt {r : Record} {i a b : ℕ} (hi : i < r.exprs.length) (he : r.exprs[i] = .juxt a b)
    (ha : a < i) (hb : b < i) {s₁ t₁ s₂ t₂ : List Item} (h₁ : r.LegsAt K a s₁ t₁) (h₂ : r.LegsAt K b s₂ t₂) :
    r.LegsAt K i (s₁ ++ s₂) (t₁ ++ t₂) := by
  obtain ⟨l₁, w₁, v₁, o₁⟩ := h₁
  obtain ⟨l₂, w₂, v₂, o₂⟩ := h₂
  have hv : nodeValue K r i = (nodeValue K r a).tensor (nodeValue K r b) := by
    rw [nodeValue_eq K r i hi, he]; simp only [ENode.value, ha, hb, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exprLegs_eq K r i hi, he]; simp only [ENode.legs, ha, hb, ite_true, l₁, l₂]; rfl
  · rw [hv, itemsWord_append', w₁, w₂]; rfl
  · rw [hv, itemsWord_append', v₁, v₂]; rfl
  · intro it hit
    simp only [List.mem_append] at hit
    rcases hit with (hit | hit) | (hit | hit)
    · exact o₁ it (List.mem_append_left _ hit)
    · exact o₂ it (List.mem_append_left _ hit)
    · exact o₁ it (List.mem_append_right _ hit)
    · exact o₂ it (List.mem_append_right _ hit)

/-- **The items of a closing** at letter `k` against the string of the node `p` and its dual, both cuts at item
boundaries. -/
theorem legsAt_close {r : Record} {i a k p : ℕ} (hi : i < r.exprs.length) (he : r.exprs[i] = .close a k p)
    (ha : a < i) {src tgt : List Item} (hl : r.LegsAt K a src tgt) {c e : List Item × List Item}
    (hc : splitItems r.program k tgt = some c)
    (hce : splitItems r.program (2 * (r.program.word p).length) c.2 = some e)
    (hw : itemsWord r.program e.1 = r.program.word p ++ WordNode.dualWord (r.program.word p)) :
    r.LegsAt K i src (c.1 ++ e.2) := by
  obtain ⟨hl, hsrc, htgt, hon⟩ := hl
  obtain ⟨hcut, hlen⟩ := splitItems_spec' r.program k tgt c hc
  obtain ⟨hcut', hlen'⟩ := splitItems_spec' r.program _ c.2 e hce
  have hv : nodeValue K r i = NVal.closeOut K.A.dim k (r.program.word p).length (nodeValue K r a) := by
    rw [nodeValue_eq K r i hi, he]; simp only [ENode.value, ha, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [exprLegs_eq K r i hi, he]; simp only [ENode.legs, ha, ite_true, hl]; simp [hc, hce, hw]
  · rw [hv]; exact hsrc
  · rw [hv]
    show _ = (nodeValue K r a).tgt.take k ++ (nodeValue K r a).tgt.drop (k + 2 * (r.program.word p).length)
    rw [← htgt, hcut, hcut', itemsWord_append', itemsWord_append', itemsWord_append', List.take_left' hlen,
      ← List.append_assoc, List.drop_left' (by rw [List.length_append, hlen, hlen'])]
  · intro it hit
    simp only [List.mem_append] at hit
    rcases hit with hit | hit | hit
    · exact hon it (List.mem_append_left _ hit)
    · exact hon it (List.mem_append_right _ (by rw [hcut]; simp [hit]))
    · exact hon it (List.mem_append_right _ (by rw [hcut, hcut']; simp [hit]))

theorem length_itemsWord_append (ws : WordProgram) (l₁ l₂ : List Item) :
    (itemsWord ws (l₁ ++ l₂)).length = (itemsWord ws l₁).length + (itemsWord ws l₂).length := by
  rw [itemsWord_append', List.length_append]

/-- **The content of the face beyond after the move, with `U`**: a vector with the items `A F C` (`F` the far side
of `U`, spelling the dual of its string) rotated by the letters of `A` (node `b₀`), juxtaposed after the emitted
vector with the items `N UI` (`UI` spelling the string of `U`, node `b₁`), closed along `U` after the letters of `N`
(node `b₂`), and rotated by the letters of `N C` (node `b₃`), has the items `A N C`. -/
theorem legsAt_beyond_some {r : Record} {b₀ b₁ b₂ b₃ ρ E k₁ k₂ k₃ pU : ℕ} (hb : b₃ < r.exprs.length)
    (h₀₁ : b₀ < b₁) (h₁₂ : b₁ < b₂) (h₂₃ : b₂ < b₃)
    (e₀ : r.exprs[b₀]'(by omega) = .rotate ρ k₁) (e₁ : r.exprs[b₁]'(by omega) = .juxt E b₀)
    (e₂ : r.exprs[b₂]'(by omega) = .close b₁ k₂ pU) (e₃ : r.exprs[b₃] = .rotate b₂ k₃)
    (hρ : ρ < b₀) (hE : E < b₁) {A F C N UI : List Item}
    (hρl : r.LegsAt K ρ [] (A ++ F ++ C)) (hEl : r.LegsAt K E [] (N ++ UI))
    (hne : ∀ it ∈ A ++ F ++ C ++ N ++ UI, it.word r.program ≠ [])
    (hk₁ : (itemsWord r.program A).length = k₁) (hk₂ : (itemsWord r.program N).length = k₂)
    (hUI : itemsWord r.program UI = r.program.word pU)
    (hF : itemsWord r.program F = WordNode.dualWord (r.program.word pU))
    (hk₃ : k₃ = (itemsWord r.program N).length + (itemsWord r.program C).length) :
    r.LegsAt K b₃ [] (A ++ N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ A ++ F ++ C ++ N ++ UI) → ∀ it ∈ l, it.word r.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  have s₀ : splitItems r.program k₁ (A ++ (F ++ C)) = some (A, F ++ C) := by
    rw [← hk₁]; exact splitItems_of_append _ _ _ (ne A (fun it h => by simp [h]))
  have l₀ := legsAt_rotate (by omega) e₀ hρ (by rw [List.append_assoc] at hρl; exact hρl) s₀
  have l₁ := legsAt_juxt (by omega) e₁ hE h₀₁ hEl l₀
  simp only [List.nil_append] at l₁
  have s₁ : splitItems r.program k₂ ((N ++ UI) ++ ((F ++ C) ++ A)) = some (N, UI ++ (F ++ (C ++ A))) := by
    rw [← hk₂]; simp only [List.append_assoc]
    exact splitItems_of_append _ _ _ (ne N (fun it h => by simp [h]))
  have hlenU : 2 * (r.program.word pU).length = (itemsWord r.program (UI ++ F)).length := by
    rw [length_itemsWord_append, hUI, hF]; simp [WordNode.dualWord]; omega
  have s₂ : splitItems r.program (2 * (r.program.word pU).length) (UI ++ (F ++ (C ++ A))) =
      some (UI ++ F, C ++ A) := by
    rw [hlenU, ← List.append_assoc]
    exact splitItems_of_append _ _ _ (ne (UI ++ F) (fun it h => by simp at h ⊢; tauto))
  have l₂ := legsAt_close (by omega) e₂ h₁₂ l₁ s₁ s₂ (by rw [itemsWord_append', hUI, hF])
  have s₃ : splitItems r.program k₃ (N ++ (C ++ A)) = some (N ++ C, A) := by
    rw [hk₃, ← length_itemsWord_append, ← List.append_assoc]
    exact splitItems_of_append _ _ _ (ne (N ++ C) (fun it h => by simp at h ⊢; tauto))
  have l₃ := legsAt_rotate hb e₃ h₂₃ l₂ s₃
  simpa [List.append_assoc] using l₃

/-- **The content of the face beyond after the move, without `U`**: a vector with the items `A C` rotated by the
letters of `A` (node `b₀`), juxtaposed after the emitted vector with the items `N` (node `b₁`), and rotated by the
letters of `N C` (node `b₃`), has the items `A N C`. -/
theorem legsAt_beyond_none {r : Record} {b₀ b₁ b₃ ρ E k₁ k₃ : ℕ} (hb : b₃ < r.exprs.length)
    (h₀₁ : b₀ < b₁) (h₁₃ : b₁ < b₃)
    (e₀ : r.exprs[b₀]'(by omega) = .rotate ρ k₁) (e₁ : r.exprs[b₁]'(by omega) = .juxt E b₀)
    (e₃ : r.exprs[b₃] = .rotate b₁ k₃)
    (hρ : ρ < b₀) (hE : E < b₁) {A C N : List Item}
    (hρl : r.LegsAt K ρ [] (A ++ C)) (hEl : r.LegsAt K E [] N)
    (hne : ∀ it ∈ A ++ C ++ N, it.word r.program ≠ [])
    (hk₁ : (itemsWord r.program A).length = k₁)
    (hk₃ : k₃ = (itemsWord r.program N).length + (itemsWord r.program C).length) :
    r.LegsAt K b₃ [] (A ++ N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ A ++ C ++ N) → ∀ it ∈ l, it.word r.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  have s₀ : splitItems r.program k₁ (A ++ C) = some (A, C) := by
    rw [← hk₁]; exact splitItems_of_append _ _ _ (ne A (fun it h => by simp [h]))
  have l₀ := legsAt_rotate (by omega) e₀ hρ hρl s₀
  have l₁ := legsAt_juxt (by omega) e₁ hE h₀₁ hEl l₀
  simp only [List.nil_append] at l₁
  have s₃ : splitItems r.program k₃ (N ++ (C ++ A)) = some (N ++ C, A) := by
    rw [hk₃, ← length_itemsWord_append, ← List.append_assoc]
    exact splitItems_of_append _ _ _ (ne (N ++ C) (fun it h => by simp at h ⊢; tauto))
  have l₃ := legsAt_rotate hb e₃ h₁₃ l₁ s₃
  simpa [List.append_assoc] using l₃

end SymPlGH.Paper.Section14Record
