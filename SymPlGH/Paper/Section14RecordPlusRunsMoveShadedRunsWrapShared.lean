module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapFacts
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsStringReach

/-!
# The shared leaves of a placed cup with its crossing (Lemma 14.40)

The record of a placed cup with its crossing (`Record.cupWrap`) has the nodes of the items of the old record and the
node `Y` of the new crossing. When every letter that `Y` reaches is reached by the node of an old item, the two
records have the same shared leaves (`Record.cupWrap_shared`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable {r : Record} {fa fW : ℕ} {Pre Rest Pw Mv Qw : List RItem} {c' K₀ Y : ℕ}

/-- **A placed cup with its crossing keeps the shared leaves**, when the letters that `Y` reaches are reached by the
nodes of old items. -/
theorem Record.cupWrap_shared (hne : fa ≠ fW) (hfa : fa < r.faces.length) (hfW : fW < r.faces.length)
    (hrA : Record.faceReading (r.faces.getD fa ([], [], 0)) = Pre ++ Rest)
    (hrW : Record.faceReading (r.faces.getD fW ([], [], 0)) = Pw ++ Mv ++ Qw)
    (hY : ∀ q, ProgReach r.program Y q → (∃ c o, r.program.getD q .empty = .letter c o) →
      ∃ p ∈ Record.itemNodes r, ProgReach r.program p q) (q : ℕ) :
    Record.SharedLeaf K (r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest)
      (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y) q ↔ Record.SharedLeaf K r q := by
  set r' := r.cupWrap fa fW (Pre ++ Mv ++ [⟨K₀, some false, Y⟩] ++ Rest) (Pw ++ [⟨K₀, some true, Y⟩] ++ Qw) c' K₀ Y
  have hall := Record.cupWrap_allItems (c' := c') (K₀ := K₀) (Y := Y) hne hfa hfW hrA hrW
  have hnodes : ∀ p, p ∈ Record.itemNodes r' ↔ p ∈ Record.itemNodes r ∨ p = Y := by
    intro p
    rw [mem_itemNodes, mem_itemNodes]
    have h1 : p ∈ r'.allItems.map RItem.node ↔ p ∈ r.allItems.map RItem.node ∨ p = Y := by
      rw [(hall.map RItem.node).mem_iff]
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      tauto
    have h2 : (∃ κ, (κ, p) ∈ Record.crossingItems r') ↔ (∃ κ, (κ, p) ∈ Record.crossingItems r) ∨ p = Y := by
      constructor
      · rintro ⟨κ, h⟩
        rcases (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mp h with e | h
        · exact .inr (Prod.mk.inj e).2
        · exact .inl ⟨κ, h⟩
      · rintro (⟨κ, h⟩ | rfl)
        · exact ⟨κ, (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mpr (.inr h)⟩
        · exact ⟨K₀, (Record.cupWrap_cross _ _ _ _ _ _ _ _ _).mpr (.inl rfl)⟩
    have h3 : Record.readoutItems r' = Record.readoutItems r := Record.cupWrap_reads _ _ _ _ _ _ _ _
    rw [h1, h2, h3]
    constructor
    · rintro ((h | h) | (h | h) | h)
      · exact .inl (.inl h)
      · exact .inr h
      · exact .inl (.inr (.inl h))
      · exact .inr h
      · exact .inl (.inr (.inr h))
    · rintro ((h | h | h) | h)
      · exact .inl (.inl h)
      · exact .inr (.inl (.inl h))
      · exact .inr (.inr h)
      · exact .inl (.inr h)
  unfold Record.SharedLeaf
  rw [show r'.program = r.program from rfl, portFree_eq (r := r) (r' := r') rfl rfl]
  constructor
  · rintro ⟨hl, hn⟩
    exact ⟨hl, fun p hp => hn p ((hnodes p).mpr (.inl hp))⟩
  · rintro ⟨hl, hn⟩
    refine ⟨hl, fun p hp hr => ?_⟩
    rcases (hnodes p).mp hp with hp | rfl
    · exact hn p hp hr
    · obtain ⟨c, o, e, -⟩ := hl
      obtain ⟨p', hp', hr'⟩ := hY q hr ⟨c, o, e⟩
      exact hn p' hp' hr'

end SymPlGH.Paper.Section14Record
