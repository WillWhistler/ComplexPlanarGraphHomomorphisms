module

public import SymPlGH.Paper.Section14RecordMoveClearVertexDec
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The contents after the cups are placed (proof of Theorem 14.10, `Clearing`)

Placing the cups of a face writes one placed cup on the map of the form of its content and one on the content, for
each cup (`placeOneCup`); the new content is the old one with the cups inserted one after the other (`insCups`,
`placeCups_spec`), and the nodes are written after the old ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

theorem nodeValue_placeCup_cv (K : RecordKit) {r : Record} {i p a n : ℕ} (hi : i < r.exprs.length)
    (h : r.exprs[i] = .placeCup p a n) (ha : a < i) :
    nodeValue K r i = NVal.insertOut n (NVal.cupOf (r.program.word p)) (nodeValue K r a) := by
  rw [nodeValue_eq K r i hi, h]
  simp only [ENode.value, if_pos ha]

/-- **One cup placed**: the expressions grow by at most two nodes, the content node moves to a later node, and its
value is the old one with the cup inserted. -/
theorem placeOneCup_spec (K : RecordKit) (s : CupState) (c : ℕ × ℕ) (hn : s.2.2 < s.1.length) :
    (∃ more, (placeOneCup s c).1 = s.1 ++ more ∧ more.length ≤ 2) ∧
      (placeOneCup s c).2.2 < (placeOneCup s c).1.length ∧
      ∀ r : Record, (placeOneCup s c).1 <+: r.exprs →
        nodeValue K r (placeOneCup s c).2.2 =
          NVal.insertOut c.1 (NVal.cupOf (r.program.word c.2)) (nodeValue K r s.2.2) := by
  obtain ⟨E, Fs, n⟩ := s
  simp only at hn
  unfold placeOneCup
  split
  · next fm _ =>
    refine ⟨⟨_, rfl, by simp⟩, by simp, fun r hr => ?_⟩
    obtain ⟨tl, htl⟩ := hr
    have hlt : E.length + 1 < r.exprs.length := by rw [← htl]; simp
    refine nodeValue_placeCup_cv K hlt ?_ (show n < E.length + 1 by omega)
    simp only [← htl]
    rw [List.getElem_append_left (by simp)]
    simp
  · refine ⟨⟨_, rfl, by simp⟩, by simp, fun r hr => ?_⟩
    obtain ⟨tl, htl⟩ := hr
    have hlt : E.length < r.exprs.length := by rw [← htl]; simp
    refine nodeValue_placeCup_cv K hlt ?_ hn
    simp only [← htl]
    rw [List.getElem_append_left (by simp)]
    simp

/-- **The cups of a face placed**: at most two nodes for each cup, written after the old ones, and the new content is
the old one with the cups inserted one after the other. -/
theorem placeCups_spec (K : RecordKit) : ∀ (cups : List (ℕ × ℕ)) (s : CupState), s.2.2 < s.1.length →
    (∃ more, (placeCups s cups).1 = s.1 ++ more ∧ more.length ≤ 2 * cups.length) ∧
      (placeCups s cups).2.2 < (placeCups s cups).1.length ∧
      ∀ r : Record, (placeCups s cups).1 <+: r.exprs →
        nodeValue K r (placeCups s cups).2.2 = insCups r.program cups (nodeValue K r s.2.2)
  | [], s, hn => ⟨⟨[], by simp [placeCups], by simp⟩, hn, fun r _ => rfl⟩
  | c :: cups, s, hn => by
    obtain ⟨⟨m₁, h₁, l₁⟩, h₂, h₃⟩ := placeOneCup_spec K s c hn
    obtain ⟨⟨m₂, h₄, l₂⟩, h₅, h₆⟩ := placeCups_spec K cups (placeOneCup s c) h₂
    have e : placeCups s (c :: cups) = placeCups (placeOneCup s c) cups := rfl
    rw [e]
    refine ⟨⟨m₁ ++ m₂, by rw [h₄, h₁, List.append_assoc], by simp; omega⟩, h₅, fun r hr => ?_⟩
    rw [h₆ r hr]
    have hr' : (placeOneCup s c).1 <+: r.exprs := List.IsPrefix.trans ⟨m₂, h₄.symm⟩ hr
    rw [h₃ r hr']
    rfl

end SymPlGH.Paper.Section14Record
