module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvCupTyped

/-!
# The unshaded bigon on records: a content rotated by its first item is typed (proof of Lemma 14.23, `Boxes`)

The content of a face rotated by its first item (`Record.rotItemFace`), when its items start with items `T₁` spelling
the string of the item and its map has the same target items, keeps the record well typed and typechecked, and its
new content and map have the target items `T₂ T₁` (`rotItemFace_typed`). A node appended to the program first keeps
the invariants at the old nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A node appended to the program keeps the invariants at the old nodes**, the items and the values. -/
theorem oldExprs_pushWord {s : Record} (hO : OldExprs K s) (nd : WordNode ℕ ℕ) (hB : Backward (s.program ++ [nd])) :
    OldExprs K (s.pushWord nd) ∧ (∀ i, (s.pushWord nd).exprLegs K i = s.exprLegs K i) ∧
      (∀ i, nodeValue K (s.pushWord nd) i = nodeValue K s i) := by
  have hext : s.Extends (s.pushWord nd) := ⟨⟨[nd], rfl⟩, ⟨[], by simp⟩⟩
  have hon := itemsOn_of_wellTyped hO.typed
  have hl : ∀ i, (s.pushWord nd).exprLegs K i = s.exprLegs K i := by
    intro i
    by_cases hi : i < s.exprs.length
    · exact exprLegs_extend hO.detached hext hO.backward hO.below hon i hi
    · have h1 : ¬ i < (s.pushWord nd).exprs.length := by simpa using hi
      unfold Record.exprLegs
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [legsFrom_eq, length_foldApp]; simp at hi ⊢; omega), List.getElem?_eq_none (by
        rw [legsFrom_eq, length_foldApp]; simp at hi ⊢; omega)]
  have hv : ∀ i, nodeValue K (s.pushWord nd) i = nodeValue K s i :=
    nodeValue_pushWord hO.detached hO.backward hO.below nd
  refine ⟨⟨hB, fun e he => ENode.nodesBelow_mono (by simp) e (hO.below e he), ?_, hO.detached⟩, hl, hv⟩
  exact wellTyped_extend hO hext fun i h₁ h₂ => by simp at h₂; omega

theorem exprTyped_pushWord {s : Record} (nd : WordNode ℕ ℕ)
    (hv : ∀ i, nodeValue K (s.pushWord nd) i = nodeValue K s i) (hT : s.ExprTyped K) :
    (s.pushWord nd).ExprTyped K := by
  intro i hi
  have := hT i hi
  simp only [Record.pushWord_exprs, hv] at this ⊢
  exact this

/-- **A content rotated by its first item is typed.** -/
theorem rotItemFace_typed (ops : KitFormOps K Kt letters bank Gen) (hrot : ops.rotInv = true)
    (M : MapClosure K.A.dim letters Gen) {s : Record} {fi : ℕ} {fm : BVForm} (hO : OldExprs K s)
    (hne : ∀ p < s.program.length, s.program.word p ≠ [])
    (hon : ∀ p < s.program.length, MagicBlocks.OnWord letters (s.program.word p))
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hf : s.FormSoundAt K Kt fm)
    (hR : OptBank bank true fm.right) (hL : OptBank bank false fm.left) {it : Item}
    (hin : it.InProgram s.program) (hwire : ∀ a, it = .wire a → a.1 ∈ letters)
    {S T₁ T₂ : List Item} (hc : s.exprLegs K fm.node = some ([], T₁ ++ T₂))
    (hm : s.exprLegs K fm.map = some (S, T₁ ++ T₂))
    (hw : itemsWord s.program T₁ = it.word s.program) (hT₁ : ∀ x ∈ T₁, x.word s.program ≠ []) :
    (s.rotItemFace ops fi it).WellTyped K ∧
      (s.rotItemFace ops fi it).exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) ∧
      (∃ S', (s.rotItemFace ops fi it).exprLegs K (s.exprs.length + 3) = some (S', T₂ ++ T₁)) ∧
      (s.ExprTyped K → s.ExprsBackward → (s.rotItemFace ops fi it).ExprTyped K) := by
  -- the items `T₁` read the same on an extended program
  have hcon : ∀ x ∈ T₁, x.InProgram s.program := by
    obtain ⟨cs, ct, hce, -, -, hcon⟩ := hO.typed fm.node hf.1
    rw [hc] at hce; cases hce
    exact fun x hx => hcon x (List.mem_append_right _ (List.mem_append_left _ hx))
  -- after a node appended to the program
  have pushed : ∀ nd : WordNode ℕ ℕ, Backward (s.program ++ [nd]) →
      (s.program ++ [nd]).word s.program.length ≠ [] →
      MagicBlocks.OnWord letters ((s.program ++ [nd]).word s.program.length) →
      itemsWord s.program T₁ = WordNode.dualWord ((s.program ++ [nd]).word s.program.length) →
      ((s.pushWord nd).rotFace ops fi s.program.length ((s.program ++ [nd]).word s.program.length).length).WellTyped K ∧
      ((s.pushWord nd).rotFace ops fi s.program.length
        ((s.program ++ [nd]).word s.program.length).length).exprLegs K (s.exprs.length + 4) = some ([], T₂ ++ T₁) ∧
      (∃ S', ((s.pushWord nd).rotFace ops fi s.program.length
        ((s.program ++ [nd]).word s.program.length).length).exprLegs K (s.exprs.length + 3) = some (S', T₂ ++ T₁)) ∧
      (s.ExprTyped K → s.ExprsBackward → ((s.pushWord nd).rotFace ops fi s.program.length
        ((s.program ++ [nd]).word s.program.length).length).ExprTyped K) := by
    intro nd hB hne' hon' hw'
    obtain ⟨hO₀, hl₀, hv₀⟩ := oldExprs_pushWord hO nd hB
    have hw₀ : itemsWord (s.pushWord nd).program T₁ = WordNode.dualWord ((s.pushWord nd).program.word s.program.length) := by
      rw [Record.pushWord_program, itemsWord_append_prog _ _ _ hcon, hw']
    have hT₀ : ∀ x ∈ T₁, x.word (s.pushWord nd).program ≠ [] := by
      intro x hx; rw [Record.pushWord_program, Item.word_append _ _ x (hcon x hx)]; exact hT₁ x hx
    have hf₀ : (s.pushWord nd).FormSoundAt K Kt fm := hf.pushWord hO.detached hO.backward hO.below nd
    obtain ⟨a, b, c, d⟩ := rotFace_typed ops hrot M hO₀ hfo hf₀ hR hL (p := s.program.length) (by simp) hne' hon'
      (by rw [hl₀]; exact hc) (by rw [hl₀]; exact hm) hw₀ hT₀
    refine ⟨a, b, c, fun hT hBk => d (exprTyped_pushWord nd hv₀ hT) (fun i h c hc => hBk i h c hc)⟩
  rcases it with ⟨p, bb⟩ | a
  · have hp : p < s.program.length := hin
    cases bb with
    | true =>
      have hw' : itemsWord s.program T₁ = WordNode.dualWord (s.program.word p) := hw
      exact rotFace_typed ops hrot M hO hfo hf hR hL hp (hne p hp) (hon p hp) hc hm hw' hT₁
    | false =>
      have e : (s.program ++ [WordNode.dual p]).word s.program.length = WordNode.dualWord (s.program.word p) := by
        rw [word_snoc]; rfl
      have h := pushed (WordNode.dual p) (backward_snoc_dual hO.backward hp)
        (by rw [e]; simpa [WordNode.dualWord] using hne p hp) (by rw [e]; exact MapClosure.onWord_dual (hon p hp))
        (by rw [e, dualWord_dualWord]; exact hw)
      simp only [Record.rotItemFace]
      have hl : (s.program ++ [WordNode.dual p]).word s.program.length = (s.pushWord (WordNode.dual p)).program.word s.program.length :=
        rfl
      rw [e, length_dualWord'] at h
      exact h
  · have e : (s.program ++ [WordNode.letter a.1 (!a.2)]).word s.program.length = WordNode.dualWord [a] := by
      rw [word_snoc]; rfl
    have h := pushed (WordNode.letter a.1 (!a.2)) (backward_snoc hO.backward (fun _ _ h => by cases h) (fun _ h => by cases h))
      (by rw [e]; simp [WordNode.dualWord])
      (by
        rw [e]; intro x hx
        simp only [WordNode.dualWord, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.mem_singleton] at hx
        subst hx; exact hwire a rfl)
      (by rw [e, dualWord_dualWord]; exact hw)
    simp only [Record.rotItemFace]
    rw [e] at h
    exact h

end SymPlGH.Paper.Section14Record
