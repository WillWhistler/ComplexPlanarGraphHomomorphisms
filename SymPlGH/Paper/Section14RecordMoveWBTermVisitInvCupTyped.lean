module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvRotTyped

/-!
# The unshaded bigon on records: a cup placed in a content is typed (proof of Lemma 14.23, `Boxes`)

A cup of the string of a node `P` placed in the content of a face at an item boundary (`Record.cupFace`), when the
items of the content and of its map are `A B` with the cut after `A`, keeps the record well typed and typechecked, and
its new content and new map have the target items `A [P, P^∨] B` (`cupFace_typed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit}

/-- **A cup placed in a content at an item boundary is typed.** -/
theorem cupFace_typed {s : Record} {fi : ℕ} {fm : BVForm} (hO : OldExprs K s)
    (hfo : s.formOfNode (s.contentOf fi) = some fm) (hf : s.FormSoundAt K Kt fm) {P : ℕ} (hP : P < s.program.length)
    {S A B : List Item} (hc : s.exprLegs K fm.node = some ([], A ++ B)) (hm : s.exprLegs K fm.map = some (S, A ++ B))
    (hne : ∀ it ∈ A, it.word s.program ≠ []) :
    (s.cupFace P fi (itemsWord s.program A).length).WellTyped K ∧
      (s.cupFace P fi (itemsWord s.program A).length).exprLegs K (s.exprs.length + 1) =
        some ([], A ++ [Item.node P false, Item.node P true] ++ B) ∧
      (s.cupFace P fi (itemsWord s.program A).length).exprLegs K s.exprs.length =
        some (S, A ++ [Item.node P false, Item.node P true] ++ B) ∧
      (s.ExprTyped K → s.ExprsBackward → (s.cupFace P fi (itemsWord s.program A).length).ExprTyped K) := by
  have hnn : fm.node < s.exprs.length := hf.1
  have hnm : fm.map < s.exprs.length := hf.2.1
  set e₁ : ENode := .placeCup P fm.map (itemsWord s.program A).length with he₁
  set e₂ : ENode := .placeCup P fm.node (itemsWord s.program A).length with he₂
  set s₁ := s.pushExprs [e₁, e₂] with hs₁
  have hrw : s.cupFace P fi (itemsWord s.program A).length =
      ((s₁.setContent fi (s.exprs.length + 1)).setForm fm.node
        ⟨s.exprs.length + 1, fm.right, fm.left, s.exprs.length⟩) := by
    unfold Record.cupFace; rw [hfo]
  have hp₁ : s₁.program = s.program := Record.pushExprs_program s _
  have hex₁ : s₁.exprs = s.exprs ++ [e₁, e₂] := Record.pushExprs_exprs s _
  have hext : s.Extends s₁ := ⟨⟨[], by rw [hp₁, List.append_nil]⟩, ⟨_, hex₁⟩⟩
  have hon := itemsOn_of_wellTyped hO.typed
  have hold : ∀ i < s.exprs.length, s₁.exprLegs K i = s.exprLegs K i := fun i hi =>
    exprLegs_extend hO.detached hext hO.backward hO.below hon i hi
  have hlen₁ : s₁.exprs.length = s.exprs.length + 2 := by rw [hex₁]; simp
  have hcut : splitItems s.program (itemsWord s.program A).length (A ++ B) = some (A, B) :=
    splitItems_of_append _ _ _ hne
  have l₁ : s₁.exprLegs K s.exprs.length = some (S, A ++ [Item.node P false, Item.node P true] ++ B) := by
    have := exprLegs_pushExprs_at K s [e₁, e₂] 0 (by simp)
    rw [Nat.add_zero] at this
    rw [this]
    simp only [List.getElem_cons_zero, he₁, ENode.legs]
    rw [if_pos hnm, hold _ hnm, hm]
    simp [hcut]
  have l₂ : s₁.exprLegs K (s.exprs.length + 1) = some ([], A ++ [Item.node P false, Item.node P true] ++ B) := by
    rw [exprLegs_pushExprs_at K s [e₁, e₂] 1 (by simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, he₂, ENode.legs]
    rw [if_pos (by omega : fm.node < s.exprs.length + 1), hold _ hnn, hc]
    simp [hcut]
  -- the values
  obtain ⟨cs, ct, hce, hcs, hct, hcon⟩ := hO.typed fm.node hnn
  rw [hc] at hce; cases hce
  obtain ⟨ms, mt, hme, hms, hmt, hmon⟩ := hO.typed fm.map hnm
  rw [hm] at hme; cases hme
  have v₁ : nodeValue K s₁ s.exprs.length = e₁.value K s.program (nodeValue K s) := by
    have := nodeValue_pushExprs_mid K s [] e₁ [e₂]
    simp only [List.nil_append, List.length_nil, Nat.add_zero] at this
    exact this
  have v₂ : nodeValue K s₁ (s.exprs.length + 1) = e₂.value K s.program (nodeValue K (s.pushExprs [e₁])) := by
    have := nodeValue_pushExprs_mid K s [e₁] e₂ []
    simpa using this
  have e₂v : nodeValue K (s.pushExprs [e₁]) fm.node = nodeValue K s fm.node := nodeValue_pushExprs_lt K s _ hnn
  have hcup : itemsWord s.program [Item.node P false, Item.node P true] =
      s.program.word P ++ WordNode.dualWord (s.program.word P) := by simp [itemsWord, Item.word]
  have hins : ∀ W : Word, W = itemsWord s.program (A ++ B) → W.take (itemsWord s.program A).length ++
      (s.program.word P ++ WordNode.dualWord (s.program.word P)) ++
        W.drop (itemsWord s.program A).length =
      itemsWord s.program (A ++ [Item.node P false, Item.node P true] ++ B) := by
    intro W hW
    subst hW
    rw [itemsWord_app, itemsWord_app, itemsWord_app, hcup, List.take_left, List.drop_left]
  have hin : ∀ it ∈ A ++ [Item.node P false, Item.node P true] ++ B, it.InProgram s.program := by
    intro it hit
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (h | h | h) | h
    · exact hcon it (List.mem_append_right _ (List.mem_append_left _ h))
    · subst h; exact hP
    · subst h; exact hP
    · exact hcon it (List.mem_append_right _ (List.mem_append_right _ h))
  have hW₁ : s₁.WellTyped K := by
    refine wellTyped_extend hO hext fun i h₁ h₂ => ?_
    rw [hlen₁] at h₂
    rw [hp₁]
    have hcases : i = s.exprs.length ∨ i = s.exprs.length + 1 := by omega
    rcases hcases with rfl | rfl
    · refine ⟨_, _, l₁, ?_, ?_, ?_⟩
      · rw [v₁, he₁]; simp only [ENode.value, NVal.insertOut]; exact hms
      · rw [v₁, he₁]; simp only [ENode.value, NVal.insertOut, NVal.cupOf]
        exact (hins _ hmt.symm).symm
      · intro it hit
        rcases List.mem_append.mp hit with h | h
        · exact hmon it (List.mem_append_left _ h)
        · exact hin it h
    · refine ⟨_, _, l₂, ?_, ?_, ?_⟩
      · rw [v₂, he₂]; simp only [ENode.value, NVal.insertOut, e₂v]; exact hcs
      · rw [v₂, he₂]; simp only [ENode.value, NVal.insertOut, NVal.cupOf, e₂v]
        exact (hins _ hct.symm).symm
      · intro it hit
        rcases List.mem_append.mp hit with h | h
        · simp at h
        · exact hin it h
  rw [hrw]
  refine ⟨hW₁, l₂, l₁, fun hT hBk => ?_⟩
  refine (show s₁.ExprTyped K from exprTyped_extend hO hext hT hBk fun i hi h₂ => ?_)
  rw [hlen₁] at hi
  have hcases : i = s.exprs.length ∨ i = s.exprs.length + 1 := by omega
  have g : ∀ j (hj : j < 2), s₁.exprs[s.exprs.length + j]? = some ([e₁, e₂][j]) := by
    intro j hj
    rw [hex₁, List.getElem?_append_right (by omega)]
    simp
  rcases hcases with rfl | rfl
  · have g0 := g 0 (by omega)
    simp only [Nat.add_zero, List.getElem_cons_zero] at g0
    rw [List.getElem?_eq_some_iff] at g0
    obtain ⟨_, g0⟩ := g0
    exact ⟨P, fm.map, _, g0⟩
  · have g1 := g 1 (by omega)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at g1
    rw [List.getElem?_eq_some_iff] at g1
    obtain ⟨_, g1⟩ := g1
    exact ⟨P, fm.node, _, g1⟩

end SymPlGH.Paper.Section14Record
