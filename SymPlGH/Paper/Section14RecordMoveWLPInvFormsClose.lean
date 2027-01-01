module

public import SymPlGH.Paper.Section14RecordMoveWLPInvFormsJuxt

/-!
# The closing step of the content of the face beyond is typed (proof of Lemma 14.23, Step 1 (c))

The closing step along `U` (`wlpCloseStep`) writes the dual of the string of `U` when needed and closes the map and the
node of the form at items spelling the closed string and its dual: the new nodes have items spelling their strings,
and the new form has the items of the old one without the closed ones (`closeStep_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit}

/-- **The items of a closing node** at the split of the items of the node it closes. -/
theorem legsAt_close_split {R : Record} {i a pos p₀ : ℕ} (hi : i < R.exprs.length) (he : R.exprs[i] = .close a pos p₀)
    (ha : a < i) {src N UI F C : List Item} (hl : R.LegsAt K a src (N ++ (UI ++ F) ++ C))
    (hN : (itemsWord R.program N).length = pos) (hUI : itemsWord R.program UI = R.program.word p₀)
    (hF : itemsWord R.program F = WordNode.dualWord (R.program.word p₀))
    (hne : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ []) : R.LegsAt K i src (N ++ C) := by
  have ne : ∀ l : List Item, (∀ it ∈ l, it ∈ N ++ UI ++ F) → ∀ it ∈ l, it.word R.program ≠ [] :=
    fun l hl it hit => hne it (hl it hit)
  have s₁ : splitItems R.program pos (N ++ ((UI ++ F) ++ C)) = some (N, (UI ++ F) ++ C) := by
    rw [← hN]; exact splitItems_of_append _ _ _ (ne N (fun it h => by simp [h]))
  have hlenU : 2 * (R.program.word p₀).length = (itemsWord R.program (UI ++ F)).length := by
    rw [length_itemsWord_append, hUI, hF]; simp [WordNode.dualWord]; omega
  have s₂ : splitItems R.program (2 * (R.program.word p₀).length) ((UI ++ F) ++ C) = some (UI ++ F, C) := by
    rw [hlenU]
    exact splitItems_of_append _ _ _ (ne (UI ++ F) (fun it h => by simp only [List.mem_append] at h ⊢; tauto))
  rw [List.append_assoc] at hl
  exact legsAt_close hi he ha hl s₁ s₂ (by rw [itemsWord_append', hUI, hF])

/-- **The closing step is typed.** -/
theorem closeStep_typed {s : Record} (hO : OldExprs K s) {fm : BVForm} (hn : fm.node < s.exprs.length)
    (hm : fm.map < s.exprs.length) (pos k p : ℕ) (inv : Bool) (hp : p < s.program.length)
    {S N UI F C : List Item} (hc : s.exprLegs K fm.node = some ([], N ++ (UI ++ F) ++ C))
    (hmap : s.exprLegs K fm.map = some (S, N ++ (UI ++ F) ++ C))
    (hN : (itemsWord s.program N).length = pos) (hUI : itemsWord s.program UI = wlpCloseWord s.program p inv)
    (hF : itemsWord s.program F = WordNode.dualWord (wlpCloseWord s.program p inv))
    (hne : ∀ p' < s.program.length, s.program.word p' ≠ []) :
    OldExprs K (wlpCloseStep s fm pos (some (k, p, inv))).1 ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.exprLegs K (wlpCloseStep s fm pos (some (k, p, inv))).2.node =
        some ([], N ++ C) ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.exprLegs K (wlpCloseStep s fm pos (some (k, p, inv))).2.map =
        some (S, N ++ C) ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1.ExprTypedFrom K s.exprs.length := by
  set g := s.exprs.length
  -- the record with the closed string written, and the closing node
  obtain ⟨s', p₀, hs'p, hs'e, hB', hw₀, hx⟩ : ∃ (s' : Record) (p₀ : ℕ), (∃ m, s'.program = s.program ++ m) ∧
      s'.exprs = s.exprs ∧ Backward s'.program ∧ s'.program.word p₀ = wlpCloseWord s.program p inv ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).1 = s'.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀] ∧
      (wlpCloseStep s fm pos (some (k, p, inv))).2 = ⟨g + 1, fm.right, fm.left, g⟩ := by
    cases inv
    · refine ⟨{ s with program := s.program ++ [.dual p] }, s.program.length, ⟨_, rfl⟩, rfl,
        backwardS_snoc hO.backward (fun _ _ e => by cases e) (fun a e => by cases e; exact hp), ?_, rfl, rfl⟩
      show (s.program ++ [WordNode.dual p]).word s.program.length = _
      rw [word_snoc_wlpi]; rfl
    · exact ⟨s, p, ⟨[], by simp⟩, rfl, hO.backward, rfl, rfl, rfl⟩
  obtain ⟨hx, hf⟩ := hx
  rw [hx, hf]
  dsimp only
  set R := s'.pushExprs [.close fm.map pos p₀, .close fm.node pos p₀]
  obtain ⟨m, hm'⟩ := hs'p
  have hRe : R.exprs = s.exprs ++ [.close fm.map pos p₀, .close fm.node pos p₀] := by
    rw [Record.pushExprs_exprs, hs'e]
  have hRp : R.program = s.program ++ m := by rw [Record.pushExprs_program, hm']
  have hE : s.Extends R := ⟨⟨m, hRp⟩, ⟨_, hRe⟩⟩
  have hlen : R.exprs.length = g + 2 := by rw [hRe]; simp [g]
  have lc := legsAt_extend hO hE (legsAt_of_typed hO.typed hc)
  have lm := legsAt_extend hO hE (legsAt_of_typed hO.typed hmap)
  have hon := lc.2.2.2
  have wr : ∀ l : List Item, (∀ it ∈ l, it.InProgram s.program) → itemsWord R.program l = itemsWord s.program l :=
    fun l h => by rw [hRp]; exact itemsWord_append_prog _ _ _ h
  have onS : ∀ it ∈ N ++ (UI ++ F) ++ C, it.InProgram s.program := fun it h =>
    (legsAt_of_typed hO.typed hc).2.2.2 it (by simp only [List.nil_append]; exact h)
  have onN : ∀ it ∈ N, it.InProgram s.program := fun it h => onS it (by simp [h])
  have onU : ∀ it ∈ UI, it.InProgram s.program := fun it h => onS it (by simp [h])
  have onF : ∀ it ∈ F, it.InProgram s.program := fun it h => onS it (by simp [h])
  have hw₀' : R.program.word p₀ = wlpCloseWord s.program p inv := by
    rw [Record.pushExprs_program]; exact hw₀
  have hneR : ∀ it ∈ N ++ UI ++ F, it.word R.program ≠ [] := by
    intro it hit
    have hin : it.InProgram s.program := by
      simp only [List.mem_append] at hit
      rcases hit with (h | h) | h
      · exact onN it h
      · exact onU it h
      · exact onF it h
    rw [hRp, Item.word_append _ _ _ hin]
    exact item_word_ne_of_inProgram hne hin
  have g0 : R.exprs[g]'(by omega) = .close fm.map pos p₀ := by simp only [hRe]; simp [g]
  have g1 : R.exprs[g + 1]'(by omega) = .close fm.node pos p₀ := by
    simp only [hRe]; simp [g]
  have l0 := legsAt_close_split (by omega) g0 hm lm (by rw [wr _ onN, hN]) (by rw [wr _ onU, hUI, hw₀'])
    (by rw [wr _ onF, hF, hw₀']) hneR
  have l1 := legsAt_close_split (by omega) g1 (by omega) lc (by rw [wr _ onN, hN]) (by rw [wr _ onU, hUI, hw₀'])
    (by rw [wr _ onF, hF, hw₀']) hneR
  have hbelow : ∀ e ∈ R.exprs, e.NodesBelow R.program.length := by
    intro e he
    rw [hRe] at he
    rcases List.mem_append.mp he with he | he
    · exact wlpNodesBelow_le (by rw [hRp]; simp) e (hO.below e he)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
      · show p₀ < R.program.length
        by_contra hc'
        have := word_eq_nil R.program p₀ (by omega)
        rw [hw₀'] at this
        have hne' := hne p hp
        cases inv <;> simp_all [wlpCloseWord, WordNode.dualWord]
  refine ⟨⟨by rw [Record.pushExprs_program]; exact hB', hbelow, wellTyped_extend hO hE fun i h₁ h₂ => ?_,
    hO.detached⟩, l1.1, l0.1, ?_⟩
  · rw [hlen] at h₂
    rcases (show i = g ∨ i = g + 1 by omega) with rfl | rfl
    · exact ⟨_, _, l0.1, l0.2.1, l0.2.2.1, l0.2.2.2⟩
    · exact ⟨_, _, l1.1, l1.2.1, l1.2.2.1, l1.2.2.2⟩
  · intro i hi hn'
    rw [hlen] at hi
    rcases (show i = g ∨ i = g + 1 by omega) with rfl | rfl
    · rw [g0]; trivial
    · rw [g1]; trivial

end SymPlGH.Paper.Section14Record
