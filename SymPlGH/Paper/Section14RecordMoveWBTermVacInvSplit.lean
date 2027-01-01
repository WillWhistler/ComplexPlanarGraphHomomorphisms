module

public import SymPlGH.Paper.Section14RecordMoveWBTermVacInvBeyondTyped

/-!
# The unshaded bigon on records: the items of a content cut at a reading (Theorem 14.10, `The content`)

The content of a face has its target items item by item of the reading, each of the length of the string of the item
(`Record.ContentItems`), and in a well-typed record with the content on the strings of the reading, the items of a
part of the reading spell the strings of that part (`content_items_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {letters : List ℕ} {r : Record}

theorem vac_length_itemWord (r : Record) (it : RItem) : (r.itemWord it).length = (r.program.word it.node).length := by
  unfold Record.itemWord
  split <;> simp [WordNode.dualWord, length_crossWord]

theorem length_itemsWord_forall₂ (r : Record) :
    ∀ {Y : List RItem} {its : List (List Item)},
      List.Forall₂ (fun (it : RItem) (l : List Item) => (itemsWord r.program l).length = (r.program.word it.node).length)
        Y its → (itemsWord r.program its.flatten).length = (Y.flatMap r.itemWord).length
  | [], [], _ => by simp [itemsWord]
  | it :: Y, l :: its, List.Forall₂.cons h t => by
    have := length_itemsWord_forall₂ r t
    simp only [List.flatten_cons, List.flatMap_cons, itemsWord_app_vi, List.length_append, h, vac_length_itemWord] at this ⊢
    omega

/-- **The items of a content, cut at a cut of its reading.** -/
theorem content_items_split (hS : StageInv K letters r) {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces)
    {Y₁ Y₂ : List RItem} (hY : Record.faceReading f = Y₁ ++ Y₂) :
    ∃ its₁ its₂ : List (List Item), r.exprLegs K f.2.2 = some ([], (its₁ ++ its₂).flatten) ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length) Y₁ its₁ ∧
      List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length) Y₂ its₂ ∧
      itemsWord r.program its₁.flatten = Y₁.flatMap r.itemWord ∧
      itemsWord r.program its₂.flatten = Y₂.flatMap r.itemWord := by
  obtain ⟨its, hl, hfa⟩ := hS.contentItems f hf
  rw [hY] at hfa
  have hlen := hfa.length_eq
  refine ⟨its.take Y₁.length, its.drop Y₁.length, by rw [List.take_append_drop]; exact hl, ?_, ?_, ?_⟩
  · have := List.forall₂_take Y₁.length hfa
    simpa using this
  · have := List.forall₂_drop Y₁.length hfa
    simpa using this
  · have h₁ : List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length) Y₁ (its.take Y₁.length) := by
      have := List.forall₂_take Y₁.length hfa; simpa using this
    have h₂ : List.Forall₂ (fun (it : RItem) (l : List Item) =>
        (itemsWord r.program l).length = (r.program.word it.node).length) Y₂ (its.drop Y₁.length) := by
      have := List.forall₂_drop Y₁.length hfa; simpa using this
    have hlt : f.2.2 < r.exprs.length := by
      by_contra hc
      unfold Record.exprLegs at hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [legsFrom_eq, length_foldApp]; omega)] at hl
      cases hl
    obtain ⟨src, tgt, e, -, ht, -⟩ := hS.typed _ hlt
    rw [hl] at e; cases e
    have hw : itemsWord r.program (its.take Y₁.length).flatten ++ itemsWord r.program (its.drop Y₁.length).flatten =
        Y₁.flatMap r.itemWord ++ Y₂.flatMap r.itemWord := by
      rw [← itemsWord_app_vi, ← List.flatten_append, List.take_append_drop, ht, hS.contentWord f hf, hY,
        List.flatMap_append]
    exact ⟨(List.append_inj hw (by rw [length_itemsWord_forall₂ r h₁])).1,
      (List.append_inj hw (by rw [length_itemsWord_forall₂ r h₁])).2⟩

end SymPlGH.Paper.Section14Record
