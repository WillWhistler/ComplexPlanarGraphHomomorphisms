module

public import SymPlGH.Even.Direct.Cut.CutGraphBaseRuns

/-!
# The words of a recipe read off the values

Lemma 14.23 (the decorated word of a run is read under its member).

A selection of segments under members has, in any group, the slots of a list of read items, one segment at a time,
when every segment under its member has the slot its item reads off the values (`slots_segSel_items`). For the
segments of a word of a recipe, each one letter, under the members of the values at the ends of its letters, the
selection has the slots of the letters of the word at those ends (`slots_segSel_word`), and the dual of the segments
under the members reversed those of the letters reversed and dualized (`slots_segSel_dualWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-- Lists of equal length related at every index are pointwise related. -/
theorem forall₂_of_getElem {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ j (h₁ : j < l₁.length) (h₂ : j < l₂.length), Rel l₁[j] l₂[j]) → List.Forall₂ Rel l₁ l₂
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => absurd h (by simp)
  | _ :: _, [], h, _ => absurd h (by simp)
  | a :: l₁, b :: l₂, h, hR => .cons (hR 0 (by simp) (by simp))
      (forall₂_of_getElem (by simpa using h) fun j h₁ h₂ => hR (j + 1) (by simp; omega) (by simp; omega))

section Read

variable {L : ExactFieldPresentation} {R : RecordDatum L} (P : DecoProgram) {G : Type} [Group G] (dv : ℕ → G)
  (leaf : ℕ → G) (w : CEnd → CutValG G) (ev : AccTerm → G)

/-- **A selection of segments has the slots of its items, one segment at a time.** -/
theorem slots_segSel_items : ∀ {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm} {items : List (ReadItem R)},
    l.length = ms.length →
    List.Forall₂ (fun (sm : (ℕ × Bool × Bool × ℕ) × AccTerm) (it : ReadItem R) =>
      (decoWordAt P sm.1.1 sm.1.2.1).map (decoSlot (R := R) dv (ev sm.2)) = readSlot leaf w it) (l.zip ms) items →
    DecoSel.slots P dv ((segSel (R := R) l ms).map ev) = items.flatMap (readSlot leaf w)
  | [], _, items, _, h => by
      cases h
      rfl
  | _ :: _, [], _, hl, _ => absurd hl (by simp)
  | s :: l, m :: ms, items, hl, h => by
      rw [List.zip_cons_cons] at h
      cases h with
      | cons hit hrest =>
          have ih := slots_segSel_items (l := l) (ms := ms) (by simpa using hl) hrest
          rw [List.flatMap_cons, ← hit, ← ih, slots_segSel, slots_segSel]
          rfl

/-- **The segments of a word, one letter each, under the members of the values at the ends `b` of its letters read the
letters of the word at those ends.** -/
theorem slots_segSel_word (a : ℕ) (b : Bool) {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    (hl : l.length = ms.length)
    (hlet : ∀ j (h : j < l.length), decoWordAt P l[j].1 l[j].2.1 =
      [((w (.own (a, j) b)).1, (w (.own (a, j) b)).2.1, [])])
    (hm : ∀ j (h : j < ms.length), ev ms[j] = (w (.own (a, j) b)).2.2) :
    DecoSel.slots P dv ((segSel (R := R) l ms).map ev) =
      (wordItems a l.length b false).flatMap (readSlot leaf w) := by
  refine slots_segSel_items P dv leaf w ev hl (forall₂_of_getElem (by simp [wordItems, hl]) fun j h₁ h₂ => ?_)
  have hj : j < l.length := by simpa [hl] using h₁
  have hjm : j < ms.length := by rw [← hl]; exact hj
  simp only [List.getElem_zip, wordItems, List.getElem_map, List.getElem_range]
  rw [hlet j hj, hm j hjm]
  simp [readSlot, decoSlot, AccTerm.eval]

/-- **The dual of the segments of a word under the members reversed reads the letters of the word at the ends `b`
reversed and dualized.** -/
theorem slots_segSel_dualWord (a : ℕ) (b : Bool) {l : List (ℕ × Bool × Bool × ℕ)} {ms : List AccTerm}
    (hl : l.length = ms.length)
    (hlet : ∀ j (h : j < l.length), decoWordAt P l[j].1 l[j].2.1 =
      [((w (.own (a, j) b)).1, (w (.own (a, j) b)).2.1, [])])
    (hm : ∀ k (h : k < ms.length), ev ms[k] = (w (.own (a, l.length - 1 - k) b)).2.2) :
    DecoSel.slots P dv ((segSel (R := R) (dualSegs l) ms).map ev) =
      (wordItems a l.length b true).reverse.flatMap (readSlot leaf w) := by
  have hdl : (dualSegs l).length = ms.length := by simp [dualSegs, hl]
  refine slots_segSel_items P dv leaf w ev hdl (forall₂_of_getElem (by simp [wordItems, hl, dualSegs])
    fun k h₁ h₂ => ?_)
  have hk : k < l.length := by
    have := h₁
    simp only [List.length_zip, dualSegs, List.length_reverse, List.length_map] at this
    omega
  have hkm : k < ms.length := by rw [← hl]; exact hk
  have hk' : l.length - 1 - k < l.length := by omega
  have hds : (dualSegs l)[k]'(by simp [dualSegs]; exact hk) =
      (l[l.length - 1 - k].1, !l[l.length - 1 - k].2.1, !l[l.length - 1 - k].2.2.1,
        l[l.length - 1 - k].2.2.2) := by
    simp [dualSegs, List.getElem_reverse]
  simp only [List.getElem_zip, List.getElem_reverse, wordItems, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  rw [hds, hm k hkm]
  have hd : decoWordAt P l[l.length - 1 - k].1 (!l[l.length - 1 - k].2.1) =
      (decoWordAt P l[l.length - 1 - k].1 l[l.length - 1 - k].2.1).reverse.map DecoLetter.dual := by
    cases h : l[l.length - 1 - k].2.1 <;> simp [decoWordAt, List.map_reverse, List.map_map, Function.comp_def,
      DecoLetter.dual]
  rw [hd, hlet _ hk']
  simp [readSlot, decoSlot, AccTerm.eval, DecoLetter.dual]

end Read

end CutGraph

end SymPlGH.Record.Direct
