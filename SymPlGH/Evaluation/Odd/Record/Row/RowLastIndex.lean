module

public import SymPlGH.Evaluation.Odd.Record.Row.RowLeafLabels
public import SymPlGH.Evaluation.Odd.Record.Row.RowWalkCongruence

/-!
# The reader index of the last letter of a selection

Lemma 15.23 (the old current of a transport is the last letter of its input), Lemma 12.9 (at a node of kind F at
the transports: the fibres of the slots of the end letter), with the quotient lemma (Lemma 12.4).

The code of a slot (`slotLegCode`) is read back as the reader index of the slot (`slotReaderIdx`, `slotReaderIdx_code`).
The reader index of the last letter of a selection (`lastReaderIdx`) is the index `a` exactly when the last letter is
the slot `a` of the last letter of the selection (`lastReaderIdx_eq_iff`). On a domain where the letters of the
selections are one word, the reader index of the last letter is a label congruence when the code of the last letter is
one (`labelCongruence_lastReaderIdx`): the last letter is then the same letter on the domain, whose slots the index
separates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core

section LastIndex

variable {n : ℕ} {readers : Fin n → ℕ} {rV : ℕ} (hs : Fintype.card (Σ a : Fin n, Fin (readers a)) ≤ rV)

include hs in
/-- **The reader index of a slot is below the number of the values.** -/
theorem slot_lt (s : Σ a : Fin n, Fin (readers a)) : (s.2 : ℕ) < rV := by
  obtain ⟨a, i⟩ := s
  have h := slotLegCode_val hs a i
  have h2 := (slotLegCode hs ⟨a, i⟩).2
  dsimp only
  omega

/-- **The reader index of a code**: the reader index of the slot with that code, `dl` at a code of no slot. -/
def slotReaderIdx (dl c : Fin rV) : Fin rV :=
  @dite _ (∃ s, slotLegCode hs s = c) (Classical.propDecidable _)
    (fun h => ⟨((Classical.choose h).2 : ℕ), slot_lt hs _⟩) (fun _ => dl)

/-- **The reader index of the code of a slot is the reader index of the slot.** -/
theorem slotReaderIdx_code (dl : Fin rV) (s : Σ a : Fin n, Fin (readers a)) :
    slotReaderIdx hs dl (slotLegCode hs s) = ⟨s.2, slot_lt hs s⟩ := by
  unfold slotReaderIdx
  split
  · rename_i h'
    have e : Classical.choose h' = s := slotLegCode_injective hs (Classical.choose_spec h')
    apply Fin.ext
    show ((Classical.choose h').2 : ℕ) = s.2
    rw [e]
  · rename_i h'
    exact absurd ⟨s, rfl⟩ h'

/-- **The reader index of the last letter of a selection**, `dl` at the empty selection. -/
def lastReaderIdx (dl : Fin rV) (tu : TSel readers) : Fin rV := slotReaderIdx hs dl (lastValue hs dl tu)

/-- **The reader index of the last letter is `a` exactly when the last letter is the slot `a` of the last letter**
of the selection. -/
theorem lastReaderIdx_eq_iff (dl : Fin rV) {tu : TSel readers} {xT : Fin n}
    (hlast : tu.getLast?.map Sigma.fst = some xT) (a : ℕ) (ha : a < rV) :
    lastReaderIdx hs dl tu = ⟨a, ha⟩ ↔ ∃ h : a < readers xT, lastValue hs dl tu = slotLegCode hs ⟨xT, ⟨a, h⟩⟩ := by
  obtain ⟨s, hs'⟩ : ∃ s, tu.getLast? = some s := by
    cases h : tu.getLast? with
    | none => rw [h] at hlast; exact absurd hlast (by simp)
    | some s => exact ⟨s, rfl⟩
  rw [hs', Option.map_some] at hlast
  have hx : s.1 = xT := Option.some.inj hlast
  have hv : lastValue hs dl tu = slotLegCode hs s := by
    unfold lastValue
    rw [hs']
    rfl
  unfold lastReaderIdx
  rw [hv, slotReaderIdx_code]
  obtain ⟨b, i⟩ := s
  dsimp only at hx
  subst hx
  constructor
  · intro h
    have hi : (i : ℕ) = a := congrArg Fin.val h
    subst hi
    exact ⟨i.2, rfl⟩
  · rintro ⟨h, e⟩
    have e' := slotLegCode_injective hs e
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at e'
    subst e'
    rfl

/-- **The codes of the last letters of selections with the same letters agree when their reader indices do.** -/
theorem lastValue_eq_of_lastReaderIdx (dl : Fin rV) {tu tu' : TSel readers} (hl : TSel.letters tu = TSel.letters tu')
    (h : lastReaderIdx hs dl tu = lastReaderIdx hs dl tu') : lastValue hs dl tu = lastValue hs dl tu' := by
  have hm : tu.getLast?.map Sigma.fst = tu'.getLast?.map Sigma.fst := by
    rw [← List.getLast?_map, ← List.getLast?_map]
    exact congrArg List.getLast? hl
  cases h₁ : tu.getLast? with
  | none =>
      rw [h₁, Option.map_none] at hm
      cases h₂ : tu'.getLast? with
      | none => unfold lastValue; rw [h₁, h₂]
      | some s' => rw [h₂, Option.map_some] at hm; exact absurd hm (by simp)
  | some s =>
      rw [h₁, Option.map_some] at hm
      have hl₁ : tu.getLast?.map Sigma.fst = some s.1 := by rw [h₁]; rfl
      have hl₂ : tu'.getLast?.map Sigma.fst = some s.1 := hm.symm
      have hv : lastValue hs dl tu = slotLegCode hs s := by unfold lastValue; rw [h₁]; rfl
      have i₁ : lastReaderIdx hs dl tu = ⟨s.2, slot_lt hs s⟩ := by unfold lastReaderIdx; rw [hv, slotReaderIdx_code]
      have i₂ : lastReaderIdx hs dl tu' = ⟨s.2, slot_lt hs s⟩ := h.symm.trans i₁
      obtain ⟨_, e₁⟩ := (lastReaderIdx_eq_iff hs dl hl₁ s.2 (slot_lt hs s)).1 i₁
      obtain ⟨_, e₂⟩ := (lastReaderIdx_eq_iff hs dl hl₂ s.2 (slot_lt hs s)).1 i₂
      exact Eq.trans e₁ e₂.symm

variable {N : ℕ} {D : Type} {op : D → D → D → D} {Dom : (Fin N → D) → Prop}

/-- **The reader index of the last letter is a label congruence** on a domain where the letters of the selections are
one word and the code of the last letter is a label congruence. -/
theorem labelCongruence_lastReaderIdx (dl : Fin rV) (sel : (Fin N → D) → TSel readers) (W : List (Fin n))
    (hW : ∀ z, Dom z → TSel.letters (sel z) = W)
    (hf : LabelCongruence op Dom fun z => lastValue hs dl (sel z)) :
    LabelCongruence op Dom fun z => lastReaderIdx hs dl (sel z) :=
  labelCongruence_comp_injOn (g := slotReaderIdx hs dl)
    (fun z z' hz hz' e => lastValue_eq_of_lastReaderIdx hs dl ((hW z hz).trans (hW z' hz').symm) e) hf

end LastIndex

end SymPlGH.Evaluation.Odd.Record
