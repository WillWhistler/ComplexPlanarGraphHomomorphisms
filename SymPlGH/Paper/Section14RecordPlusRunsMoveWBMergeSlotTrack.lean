module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapRecord

/-!
# The letters of the readings through the steps of the merged content (Theorem 14.10, `The diagram`)

`SlotTrack r t X`: the target items `t` of a step of the merged content read the items `X` of the old readings. Then
the letters of the reading `X` (`Record.itemSlots`) pass through the steps exactly as the letters of the target: a
rotation by the items `X` of `X ++ Y` rotates them by the number of letters of `X`, which is the number of letters
of the rotation (`SlotTrack.rot`); a juxtaposition appends them (`SlotTrack.append`); a closing of the two items `a b`
after `X₁` keeps the letters before the closed ports and after them, the closed ports standing at the letters of
`a b` (`SlotTrack.close`, `itemSlots_close`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The target items `t` read the items `X`.** -/
structure SlotTrack (r : Record) (t : List Item) (X : List RItem) : Prop where
  word : itemsWord r.program t = X.flatMap r.itemWord
  prog : ∀ it ∈ t, it.InProgram r.program

theorem ReadTrack.slotTrack {t : List Item} {X : List RItem} {T : List WPos} (h : ReadTrack Cat K r t X T) :
    SlotTrack r t X :=
  ⟨h.word, h.prog⟩

/-- **Through a rotation**: the letters of the reading rotate by the letters of the rotation. -/
theorem SlotTrack.rot {t t' : List Item} {X Y : List RItem} {o : Option (List (ℕ × Bool) × List (ℕ × Bool))}
    (h : SlotTrack r t (X ++ Y)) (hr : RotItems Cat r.program (X.flatMap r.itemWord).length t o t')
    (hn : o = none → X = []) :
    SlotTrack r t' (Y ++ X) ∧ Cat.rotOLen r.program o = (Record.itemSlots Cat r X).length ∧
      Record.itemSlots Cat r (Y ++ X) = (Record.itemSlots Cat r (X ++ Y)).rotate (Cat.rotOLen r.program o) := by
  obtain ⟨w', i', -, W₁, W₂, -, -, l, rl⟩ := rot_reading (Cat := Cat) r h.prog h.word hr hn
  have e : Cat.rotOLen r.program o = (Record.itemSlots Cat r X).length := by rw [rl, l]
  exact ⟨⟨w', i'⟩, e, by rw [e, itemSlots_rotate]⟩

theorem SlotTrack.append {t₁ t₂ : List Item} {X₁ X₂ : List RItem} (h₁ : SlotTrack r t₁ X₁)
    (h₂ : SlotTrack r t₂ X₂) : SlotTrack r (t₁ ++ t₂) (X₁ ++ X₂) := by
  refine ⟨?_, fun it hit => ?_⟩
  · have w1 := h₁.word
    have w2 := h₂.word
    simp only [itemsWord, List.flatMap_append] at w1 w2 ⊢
    rw [w1, w2]
  · rcases List.mem_append.mp hit with h | h
    · exact h₁.prog it h
    · exact h₂.prog it h

/-- **Through a closing of the two items `a b` after the items `X₁`.** -/
theorem SlotTrack.close {t t' : List Item} {X₁ X₂ : List RItem} {a b : RItem} {A B : List (ℕ × Bool)}
    {y : ℕ × Bool} (h : SlotTrack r t (X₁ ++ a :: b :: X₂))
    (hc : CloseItems Cat r.program (X₁.flatMap r.itemWord).length t (some (A, y, B)) t')
    (hab : ∀ p, y.1 = Cat.flatAddr r.program p → p < r.program.length →
      (r.itemWord a ++ r.itemWord b).length = 2 * (r.program.word p).length) :
    SlotTrack r t' (X₁ ++ X₂) ∧ Cat.pLen r.program A = (Record.itemSlots Cat r X₁).length ∧
      2 * Cat.plen r.program y = (Record.itemSlots Cat r [a, b]).length := by
  obtain ⟨M, hWM, hM⟩ := (closeItems_ports hc h.prog).1 _ rfl
  obtain ⟨p₀, c₁, c₂, d₁, d₂, hp₀, hs1, hs2, hw, hA, hy, hB, ht'⟩ := hc
  simp only at hA hy hB hWM hM
  obtain ⟨e1, wc₁, wc₂, lA, -⟩ := split_reading (Cat := Cat) r h.prog (X := X₁) (Y := a :: b :: X₂)
    (by rw [h.word]) hs1
  rw [← hA] at lA
  have ic₂ : ∀ it ∈ c₂, it.InProgram r.program := fun it hit => h.prog it (by rw [e1]; simp [hit])
  have hlen := hab p₀ (by rw [hy]) hp₀
  have wc₂' : itemsWord r.program c₂ = ([a, b] ++ X₂).flatMap r.itemWord := by rw [wc₂]; simp
  obtain ⟨e2, -, wd₂, lM, -⟩ := split_reading (Cat := Cat) r ic₂ wc₂' (by
    rw [show ([a, b].flatMap r.itemWord).length = 2 * (r.program.word p₀).length by simpa using hlen]; exact hs2)
  have hMd : M = Cat.ports r.program d₁ := by
    have h' := hWM
    rw [e1, e2, ports_append_items, ports_append_items, hA, hB] at h'
    simp only [List.append_assoc] at h'
    exact (List.append_cancel_right (List.append_cancel_left h')).symm
  refine ⟨⟨?_, fun it hit => ?_⟩, lA, by rw [← hM, hMd, lM]⟩
  · rw [ht']; simp only [itemsWord, List.flatMap_append] at wd₂ wc₁ ⊢
    rw [wc₁, wd₂]
  · rw [ht'] at hit
    rcases List.mem_append.mp hit with h' | h'
    · exact h.prog it (by rw [e1]; simp [h'])
    · exact ic₂ it (by rw [e2]; simp [h'])

/-- The letters of the reading after a closing: those before the closed ports and those after them. -/
theorem itemSlots_close (r : Record) (X₁ X₂ : List RItem) (a b : RItem) {n m : ℕ}
    (hn : n = (Record.itemSlots Cat r X₁).length) (hm : m = (Record.itemSlots Cat r [a, b]).length) :
    Record.itemSlots Cat r (X₁ ++ X₂) =
      (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).take n ++
        (Record.itemSlots Cat r (X₁ ++ a :: b :: X₂)).drop (n + m) := by
  rw [show X₁ ++ a :: b :: X₂ = X₁ ++ ([a, b] ++ X₂) by simp, itemSlots_append, itemSlots_append, itemSlots_append,
    hn, hm, List.take_left, ← List.append_assoc, ← List.length_append, List.drop_left]

end SymPlGH.Paper.Section14Record
