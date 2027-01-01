module

public import SymPlGH.Paper.Section14PlusRotNodeSimSides
public import SymPlGH.Paper.Section14RecordPlusRotSides
public import SymPlGH.Paper.Section14RecordPlusValueFold

/-!
# The sides and the ports of the maps of rotated forms of a record of the run (Lemma 14.36, with Lemma 14.43)

At a record whose maps of rotations read sides of rotations (`Record.RotSides`: each side is the identity of the string
of a node `p` or the map `β⁻¹` of it past a wire, with `k = |p|`) and whose program has no empty word:

* a side that is an identity has no item left of the string in its source and none right of it in its target, and a
  side that is a map `β⁻¹` has one wire in each (`rotSide_items`); so where the disc has the side (a map `β`) the side
  has one wire in its source and in its target, and where it has not the side has no items there (`rotSide_wire`,
  the input `hwire` of `nodeSimStepCI'_rotMap_of`);
* the first items of the target of the map form a nonempty list of nodes, so the string of the rotation has a port
  (`rotNodeAt_ports_ne_nil`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) {r : Record}

theorem rotSide_pos {i k t : ℕ} (hs : r.RotSide i k t) (hne : ∀ p < r.program.length, r.program.word p ≠ []) :
    k ≠ 0 := by
  obtain ⟨-, p, hp, hk, -⟩ := hs
  rw [← hk]
  exact fun h0 => hne p hp (List.length_eq_zero_iff.mp h0)

/-- **The items of a side of a rotation left of the string in its source and right of it in its target**: none for an
identity, one wire each for a map `β⁻¹`. -/
theorem rotSide_items {i k t : ℕ} (hs : r.RotSide i k t) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    {l : List Item × List Item} (hl : r.exprLegs K t = some l) {c c' : List Item × List Item}
    (hc : splitItems r.program ((itemsWord r.program l.1).length - k) l.1 = some c)
    (hc' : splitItems r.program k l.2 = some c') :
    (c.1 = [] ∧ c'.2 = []) ∨ ∃ a b, c.1 = [.wire a] ∧ c'.2 = [.wire b] := by
  have hk0 := rotSide_pos hs hne
  obtain ⟨-, p, hp, hk, hid | ⟨w, htr⟩⟩ := hs
  · left
    obtain ⟨ht, he⟩ := List.getElem?_eq_some_iff.mp hid
    rw [exprLegs_eq _ r t ht, he] at hl
    simp only [ENode.legs, Option.some.injEq] at hl
    subst hl hk
    simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, Nat.sub_self,
      splitItems, ↓reduceIte, Option.some.injEq] at hc
    subst hc
    simp only [Item.word, splitItems, hk0, ↓reduceIte, le_refl, Nat.sub_self, Option.map_some,
      Option.some.injEq] at hc'
    subst hc'
    exact ⟨rfl, rfl⟩
  · right
    obtain ⟨ht, he⟩ := List.getElem?_eq_some_iff.mp htr
    rw [exprLegs_eq _ r t ht, he] at hl
    obtain ⟨x, y, hsrc, htgt⟩ := hrot (r.program.word p) w
    simp only [ENode.legs, hsrc, htgt, Bool.not_true, Option.some.injEq] at hl
    subst hl hk
    have hL : (r.program.word p).length ≠ 0 := hk0
    simp only [kitItems, Bool.false_eq_true, ↓reduceIte, List.length_cons,
      List.drop_append_of_le_length le_rfl] at hc hc'
    refine ⟨x, y, ?_, ?_⟩
    · simp [itemsWord, Item.word, splitItems] at hc
      rw [← hc]
    · simp [splitItems, Item.word, hL] at hc'
      rw [← hc']

theorem exprs_of_getD {i tR tL j k : ℕ} (hi : r.exprs.getD i (.cup 0) = .rotMap tR tL j k) :
    r.exprs[i]? = some (.rotMap tR tL j k) := by
  rw [List.getD_eq_getElem?_getD] at hi
  cases h : r.exprs[i]? with
  | none => rw [h] at hi; cases hi
  | some e => rw [h] at hi; exact congrArg some hi

/-- **The shapes of the sides of a map of a rotated form** (`hwire` of `nodeSimStepCI'_rotMap_of`): where the disc has
a side, it has one wire in its source and in its target; where it has not, no items there. -/
theorem rotSide_wire (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    (hrot : ∀ W w, ∃ x y, (K.transport W w true).src = x :: W ∧ (K.transport W w true).tgt = W ++ [y])
    {leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature} {i tR tL j k : ℕ} :
    ∀ cJ cR cL cLt cRt, RotNodeAt K r i tR tL j k cJ cR cL cLt cRt → ∀ oR oL,
      SideSpec Cat r.program leg K i 0 3
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cR.1)
        (itemsWord r.program cRt.2) oR →
      SideSpec Cat r.program leg K i 1 2
        (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1))) (itemsWord r.program cL.1)
        (itemsWord r.program cLt.2) oL →
      ((∀ sp, oR = some sp → ∃ a b, cR.1 = [.wire a] ∧ cRt.2 = [.wire b]) ∧ (oR = none → cR.1 = [] ∧ cRt.2 = [])) ∧
        ((∀ sp, oL = some sp → ∃ a b, cL.1 = [.wire a] ∧ cLt.2 = [.wire b]) ∧ (oL = none → cL.1 = [] ∧ cLt.2 = [])) := by
  intro cJ cR cL cLt cRt hnode oR oL sR sL
  obtain ⟨hi, lR, lL, lJ, hR, hL, -, -, hcR, hcL, hcLt, hcRt, -⟩ := hnode
  obtain ⟨siR, siL⟩ := hrs i tR tL j k (exprs_of_getD hi)
  have one : ∀ {c c' : List Item × List Item} {o : Option (RotSide P)} {ji ja : ℕ},
      ((c.1 = [] ∧ c'.2 = []) ∨ ∃ a b, c.1 = [.wire a] ∧ c'.2 = [.wire b]) →
      SideSpec Cat r.program leg K i ji ja (WordNode.dualWord (Cat.pws r.program (Cat.ports r.program cJ.1)))
        (itemsWord r.program c.1) (itemsWord r.program c'.2) o →
      (∀ sp, o = some sp → ∃ a b, c.1 = [.wire a] ∧ c'.2 = [.wire b]) ∧ (o = none → c.1 = [] ∧ c'.2 = []) := by
    intro c c' o ji ja hsh hsp
    rcases hsh with ⟨h1, h2⟩ | ⟨a, b, h1, h2⟩
    · refine ⟨fun sp hsp' => ?_, fun _ => ⟨h1, h2⟩⟩
      subst hsp'
      obtain ⟨a, b, N, x, y, hS, -⟩ := hsp
      rw [h1] at hS
      simp [itemsWord] at hS
    · refine ⟨fun _ _ => ⟨a, b, h1, h2⟩, fun ho => ?_⟩
      subst ho
      obtain ⟨hS, -⟩ := hsp
      rw [h1] at hS
      simp [itemsWord, Item.word] at hS
  exact ⟨one (rotSide_items K siR hne hrot hR hcR hcRt) sR, one (rotSide_items K siL hne hrot hL hcL hcLt) sL⟩

/-- **The string of every rotation has a port**: the first items of the target of the map, split at `k = |p| > 0`,
form a nonempty list of nodes. -/
theorem rotNodeAt_ports_ne_nil (hrs : r.RotSides) (hne : ∀ p < r.program.length, r.program.word p ≠ [])
    {i tR tL j k : ℕ} {cJ cR cL cLt cRt : List Item × List Item} (hnode : RotNodeAt K r i tR tL j k cJ cR cL cLt cRt) :
    Cat.ports r.program cJ.1 ≠ [] := by
  obtain ⟨hi, lR, lL, lJ, -, -, -, hcJ, -, -, -, -, hn⟩ := hnode
  have hk0 := rotSide_pos (hrs i tR tL j k (exprs_of_getD hi)).1 hne
  have hne1 : cJ.1 ≠ [] := by
    cases h : lJ.2 with
    | nil => rw [h] at hcJ; simp [splitItems, hk0] at hcJ
    | cons it l =>
        rw [h] at hcJ
        simp only [splitItems, hk0, ↓reduceIte] at hcJ
        split_ifs at hcJ
        obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp hcJ
        simp
  obtain ⟨it, rest, hc⟩ := List.exists_cons_of_ne_nil hne1
  rw [hc] at hn
  simp only [List.all_cons, Bool.and_eq_true] at hn
  rw [hc]
  cases it with
  | node p b => simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]
  | wire a => simp [itemIsNode] at hn

end SymPlGH.Paper.Section14Record
