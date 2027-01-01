module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveCloseChains

/-!
# The closing against the crossing `K₀` transfers the runs (proof of Lemma 14.8)

The record after the closing transfers the runs of the record with the crossing `K₀` (`Record.RunTransfer`), with no
new runs: the letters go back through `backW`, the ends stay, the markers are the old ones with their ports renamed,
the old leaves are the leaves of the program, and the chains are those of `Record.CloseHyp.chains`. So the closing
keeps the runs of the diagram (`Record.CloseHyp.plusRunInvW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

namespace Record.CloseHyp

variable {r₀ r₁ : Record} {K₀ y top c₀ f₀ : ℕ} {I₁ I₂ : List RItem}
  (H : Record.CloseHyp Cat K r₀ r₁ K₀ y top c₀) (C : Record.CloseAt r₀ K₀ y top c₀ f₀ I₁ I₂)
  {T : List Item} {cc ee : List Item × List Item} (U : Record.CloseCut K r₁ y top c₀ T cc ee)
  (hsome : ∃ x, (Cat.plusFrom r₁.program (Cat.legTag r₁.program) K (r₁.exprLegs K) 0 [] r₁.exprs).getD top none = some x)
  (hRI : RunInv K H.r') (hS : H.Shape cc ee)

include H in
/-- The leaves of the program after the closing are the old leaves. -/
theorem progLeaf_iff (q : ℕ) :
    (∃ c o, H.r'.program.getD q .empty = .letter c o) ↔ IsProgLeaf r₀.program q := by
  rw [H.prog0]
  constructor
  · rintro ⟨c, o, h⟩
    by_cases hq : q < r₀.program.length
    · refine ⟨hq, c, o, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq] at h
      rwa [List.getD_eq_getElem?_getD]
    · exfalso
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)] at h
      by_cases he : q - r₀.program.length = 0
      · rw [he] at h; simp at h
      · rw [List.getElem?_eq_none (by simp; omega)] at h; simp at h
  · rintro ⟨hq, c, o, h⟩
    refine ⟨c, o, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
    rwa [List.getD_eq_getElem?_getD] at h

include H in
theorem getD_old {q : ℕ} (hq : q < r₀.program.length) :
    H.r'.program.getD q .empty = r₀.program.getD q .empty := by
  rw [H.prog0, List.getD_eq_getElem?_getD, List.getElem?_append_left hq, List.getD_eq_getElem?_getD]

include H C U hsome hRI hS

/-- **The closing against the crossing `K₀` transfers the runs.** -/
theorem runTransfer (hF : Cat.FlatCat) (hNew : Cat.FlatNew) (hr : PlusRunInvW Cat K r₀) :
    Record.RunTransfer Cat K r₀ H.r' (H.backW f₀ cc ee) id (fun _ => False) (IsProgLeaf r₀.program) where
  newClosed := fun _ _ _ h => h.elim
  newArcs := fun _ _ h => h.elim
  newStarts := fun _ _ h => h.elim
  letter := fun _ hx _ => H.letter_back C U hsome hRI hS hx
  linkBack := fun _ _ h => H.linkBackC C U hsome hRI hS h
  linkEnd := fun _ _ hx _ ha _ h => H.linkEnd C U hsome hRI hS hx ha h
  wend := fun a ha => ⟨(H.wend_iff C U hsome hRI hS a).mpr ha, id⟩
  wend' := fun a ha _ => by
    rw [H.backW_end C U hsome hRI hS ha]; exact (H.wend_iff C U hsome hRI hS a).mp ha
  fbEnd := fun a ha => H.backW_end C U hsome hRI hS ((H.wend_iff C U hsome hRI hS a).mpr ha)
  bfEnd := fun a ha _ => H.backW_end C U hsome hRI hS ha
  aux := fun a ha _ => by rw [H.backW_end C U hsome hRI hS ha]; exact H.aux_iff C U hsome hRI hS a
  start := fun a ha _ => by rw [H.backW_end C U hsome hRI hS ha]; exact H.start_iff C U hsome hRI hS a
  codes := by
    intro f f' e e' he he' hf hf' hc
    rw [H.facesLenC] at hf hf'
    rw [H.markers_eq C U hsome hRI hS hf] at he
    rw [H.markers_eq C U hsome hRI hS hf'] at he'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨m', hm', rfl⟩ := List.mem_map.mp he'
    obtain ⟨h1, h2⟩ := hr.codes f f' m m' hm hm' hf hf' hc
    exact ⟨h1, by rw [h2]⟩
  chains := H.chains C U hsome hRI hS hF hNew hr
  oldLeaf := fun q h => (H.progLeaf_iff q).mp h
  oldLt := fun _ h _ => h.1
  oldNode := fun _ h => H.getD_old h.1
  shared := fun q _ => H.shared_iff q
  leafOcc := fun _ h p x hx => H.leafOcc C U hsome hRI hS hF h.1 p x hx
  newOcc := fun _ _ _ _ _ h => h

/-- **The closing against the crossing `K₀` keeps the runs of the diagram.** -/
theorem plusRunInvW (hF : Cat.FlatCat) (hNew : Cat.FlatNew) (hr : PlusRunInvW Cat K r₀) :
    PlusRunInvW Cat K H.r' :=
  plusRunInvW_of_runTransfer (H.runTransfer C U hsome hRI hS hF hNew hr) hr

end Record.CloseHyp

end SymPlGH.Paper.Section14Record
