module

public import SymPlGH.Paper.Section14RecordPlusValueFold
public import SymPlGH.Paper.Section14RecordStepInterface

/-!
# The cups of the wiring record (Lemma 14.39 (c))

At a record whose expressions refer backwards, the items at the legs of a node are those of its operands
(`exprLegs_eq`). So, read off the items (`Record.exprLegs`):
* a cup `cup p` is the cup of the node `p` of the program, its two legs at the items given by `p`, forwards and dual;
* a placed cup `placeCup p a k` puts the two legs of the cup of `p` into the target of `a`, between consecutive items,
  after the items of the first `k` letters;
* the pairing of a closing `close a k p` is that of consecutive items of the target of `a`, after the items of the
  first `k` letters, whose letters are the string of `p` followed by its dual, item by item;
* a rotation `rotate a k` bends the items of the first `k` letters of the target of `a` round it, at an item boundary.
With `Record.ContentItems` the legs of the content of every face stand at the items of its reading, a reading item
standing at consecutive items whose strings make up its string (`wiringCups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

variable (K : RecordKit) {r : Record}

/-- **Lemma 14.39 (c), the cups**, at a record whose expressions refer backwards. -/
theorem wiringCups (hback : r.ExprsBackward) (i : ℕ) (hi : i < r.exprs.length) :
    (∀ p, r.exprs[i] = .cup p → r.exprLegs K i = some ([], [Item.node p false, Item.node p true])) ∧
    (∀ p a k, r.exprs[i] = .placeCup p a k → ∀ y, r.exprLegs K i = some y →
      ∃ x c, r.exprLegs K a = some x ∧ splitItems r.program k x.2 = some c ∧
        y = (x.1, c.1 ++ [Item.node p false, Item.node p true] ++ c.2)) ∧
    (∀ a k p, r.exprs[i] = .close a k p → ∀ y, r.exprLegs K i = some y →
      ∃ x c d, r.exprLegs K a = some x ∧ splitItems r.program k x.2 = some c ∧
        splitItems r.program (2 * (r.program.word p).length) c.2 = some d ∧
        itemsWord r.program d.1 = r.program.word p ++ WordNode.dualWord (r.program.word p) ∧ y = (x.1, c.1 ++ d.2)) ∧
    (∀ a k, r.exprs[i] = .rotate a k → ∀ y, r.exprLegs K i = some y →
      ∃ x c, r.exprLegs K a = some x ∧ x.1 = [] ∧ splitItems r.program k x.2 = some c ∧ y = (x.1, c.2 ++ c.1)) := by
  have hE := exprLegs_eq K r i hi
  refine ⟨fun p hp => ?_, fun p a k hp y hy => ?_, fun a k p hp y hy => ?_, fun a k hp y hy => ?_⟩
  · rw [hE, hp]; rfl
  · have hlt := hback i hi a (by rw [hp]; simp [ENode.refs])
    rw [hE, hp] at hy
    simp only [ENode.legs, hlt, if_true, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hy
    obtain ⟨x, hx, c, hc, rfl⟩ := hy
    exact ⟨x, c, hx, hc, rfl⟩
  · have hlt := hback i hi a (by rw [hp]; simp [ENode.refs])
    rw [hE, hp] at hy
    simp only [ENode.legs, hlt, if_true, Option.bind_eq_some_iff] at hy
    obtain ⟨x, hx, c, hc, d, hd, hy⟩ := hy
    split at hy
    · rename_i hw
      exact ⟨x, c, d, hx, hc, hd, hw, (Option.some.inj hy).symm⟩
    · simp at hy
  · have hlt := hback i hi a (by rw [hp]; simp [ENode.refs])
    rw [hE, hp] at hy
    simp only [ENode.legs, hlt, if_true, Option.bind_eq_some_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    split at hy
    · rename_i h0
      simp only [Option.map_eq_some_iff] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨x, c, hx, h0, hc, rfl⟩
    · simp at hy

end SymPlGH.Paper.Section14Record
