module

public import SymPlGH.Paper.Section14RecordMoveM2RunContentLive

/-!
# The cuts of the contents at the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The content of a face of the rotated record has the target items of its view, one group of items for each item of
the view (`m2RotStage_view`). A cut of the view after items with `m2Pos` letters is therefore a cut of the target
items at the letter `m2Pos` (`m2RotStage_cut`): this is the cut at which the cups are placed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- The view of a face depends only on its darts and entries. -/
theorem m2View_of_entries {f g : List ℕ × List (List RItem) × ℕ} (h₁ : f.1 = g.1) (h₂ : f.2.1 = g.2.1) :
    r.m2View d f = r.m2View d g := by
  unfold Record.m2View Record.faceReading
  rw [h₁, h₂]

/-- A face of a record that agrees with the record has a face of the record with its darts and entries. -/
theorem M2RotAgree.face_of {r₁ : Record} (hA : M2RotAgree r r₁) {f₁ : List ℕ × List (List RItem) × ℕ}
    (hf₁ : f₁ ∈ r₁.faces) : ∃ f ∈ r.faces, f₁.1 = f.1 ∧ f₁.2.1 = f.2.1 := by
  have hm : (f₁.1, f₁.2.1) ∈ r₁.faces.map (fun f => (f.1, f.2.1)) := List.mem_map_of_mem hf₁
  rw [hA.faces] at hm
  obtain ⟨f, hf, e⟩ := List.mem_map.mp hm
  exact ⟨f, hf, ((Prod.mk.inj e).1).symm, ((Prod.mk.inj e).2).symm⟩

/-- **Target items grouped along a reading are cut along a cut of the reading**, when every item has letters. -/
theorem splitItems_of_groups (ws : WordProgram) {P S : List RItem} {its : List (List Item)}
    (hF : List.Forall₂ (fun (it : RItem) l => (itemsWord ws l).length = (ws.word it.node).length) (P ++ S) its)
    (hne : ∀ x ∈ its.flatten, x.word ws ≠ []) :
    ∃ itsP itsS, its = itsP ++ itsS ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord ws l).length = (ws.word it.node).length) P itsP ∧
      List.Forall₂ (fun (it : RItem) l => (itemsWord ws l).length = (ws.word it.node).length) S itsS ∧
      splitItems ws (itemLetters ws P) its.flatten = some (itsP.flatten, itsS.flatten) := by
  obtain ⟨itsP, itsS, rfl, hP, hS⟩ := forall₂_split_m2c P S hF
  refine ⟨itsP, itsS, rfl, hP, hS, ?_⟩
  rw [← itemsWord_length_of_forall₂ ws hP, List.flatten_append]
  exact splitItems_of_append ws _ _ fun x hx => hne x (by rw [List.flatten_append]; exact List.mem_append_left _ hx)

/-- The items of a vector of a record of the run have letters. -/
theorem items_word_ne {r₁ : Record} (hI₁ : RunInvCore K r₁) {i : ℕ} {src tgt : List Item}
    (hl : r₁.exprLegs K i = some (src, tgt)) : ∀ x ∈ tgt, x.word r₁.program ≠ [] := by
  intro x hx
  have hx' := itemsOn_of_wellTyped hI₁.typed _ _ hl x (List.mem_append_right _ hx)
  cases x with
  | node j b =>
    have := hI₁.wordsNonempty j hx'
    cases b <;> simp [Item.word, WordNode.dualWord, this]
  | wire x => simp [Item.word]

section Stage

variable {Kt : OpenKit} {letters : List ℕ}
  (ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))

/-- **The cut of the content of the face of `ra` at the letter of the cups**, from a cut of its view after items
with `m2Pos` letters. -/
theorem m2RotStage_cut (hI : RunInv K r) (hFS : r.FormsSound K Kt) (hK : K.DetachedLocal)
    (hI₁ : RunInvCore K (m2RotStage ops r d))
    (hface : ∃ f ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f.1)
    (hC : ∀ f₁ ∈ (m2RotStage ops r d).faces, (m2RotStage ops r d).m2Ra d ∈ f₁.1 → ∃ Pi Si,
      r.m2View d f₁ = Pi ++ Si ∧ itemLetters (m2RotStage ops r d).program Pi = (m2RotStage ops r d).m2Pos d) :
    ∀ tgt, (m2RotStage ops r d).exprLegs K ((m2RotStage ops r d).m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems (m2RotStage ops r d).program ((m2RotStage ops r d).m2Pos d) tgt = some s := by
  intro tgt htgt
  obtain ⟨hm, hra⟩ := m2CupFace_mem hface
  obtain ⟨Pi, Si, hv, hpos⟩ := hC _ hm hra
  obtain ⟨its, hl, hF, -⟩ := m2RotStage_view (d := d) ops hI hFS hK _ hm
  rw [hv] at hF
  rw [hl] at htgt
  obtain rfl : its.flatten = tgt := Option.some.inj htgt |> fun e => (Prod.mk.inj e).2
  obtain ⟨itsP, itsS, _, _, _, hs⟩ := splitItems_of_groups _ hF (items_word_ne hI₁ hl)
  rw [← hpos]
  exact ⟨_, hs⟩

end Stage

end SymPlGH.Paper.Section14Record
