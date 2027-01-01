module

public import SymPlGH.Paper.Section14CompositeSourcesNodes
public import SymPlGH.Paper.Section14RecordPlusRotSides

/-!
# The nodes whose sources need no look at the construction (Section 14.10, Lemma 14.43, 'A port is bounded')

Most nodes of the expressions have a checked source whatever move wrote them: a placed cup, a closing, a fixed scalar
and a bending have the source of the node they act on (`srcOK_placeCup` and the like); a rotation and a cup have the
empty source; a fixed tensor on no source has the empty source; the map `φ_ψ` of a detached tree has the wire of its
base vector, by the kit; a transport and an identity are loose; and the map of a rotation, whose sides are an identity
or the inverse map `β` of the string of a node of the length of the rotation (`Record.RotSide`), has the wires of the
two sides (`mapW_rotMap`). The other nodes (fixed tensors with a source, juxtapositions, tensor products, maps applied
to nodes and composites) are the **critical** nodes (`ENode.Critical`), which a move checks itself.
`srcOK_of_not_critical`: a node that is not critical is checked when the earlier nodes are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

/-- **The critical nodes**: a fixed tensor with a source, a juxtaposition, a tensor product, a map applied to a node
and a composite of two maps. -/
def ENode.Critical : ENode → Prop
  | .fixed _ s _ => s ≠ []
  | .fixedMap _ s _ => s ≠ []
  | .juxt _ _ => True
  | .mtensor _ _ => True
  | .apply _ _ => True
  | .mcomp _ _ => True
  | _ => False

variable {K : RecordKit} {R : Record}

section Unary

variable {j a : ℕ} (ha : a < j → Record.SrcOK K R a)
include ha

/-- Items of the node `j` from an earlier node `a` only. -/
theorem mapW_of_lt_or {n : ℕ} (hlt : a < j → Record.MapW K R n a)
    (hlegs : ∀ S T, R.exprLegs K j = some (S, T) → ∃ T', (if a < j then R.exprLegs K a else none) = some (S, T') ∨
      (∃ U, (if a < j then R.exprLegs K a else none) = some (U ++ S, T'))) : Record.MapW K R n j := by
  intro S T hL
  obtain ⟨T', h | ⟨U, h⟩⟩ := hlegs S T hL
  · split at h
    · next hlt' => exact hlt hlt' S T' h
    · cases h
  · split at h
    · next hlt' => exact (hlt hlt' _ T' h).of_append_right
    · cases h

theorem srcOK_placeCup {p i : ℕ} (he : R.exprs[j]? = some (.placeCup p a i)) : Record.SrcOK K R j := by
  by_cases hlt : a < j
  · rcases ha hlt with hl | hw
    · exact Or.inl (.placeCup he hl)
    · exact Or.inr (mapW_placeCup hw he)
  · refine Or.inr fun S T hL => ?_
    rw [legs_at he] at hL
    simp [ENode.legs, hlt] at hL

theorem srcOK_close {i p : ℕ} (he : R.exprs[j]? = some (.close a i p)) : Record.SrcOK K R j := by
  by_cases hlt : a < j
  · rcases ha hlt with hl | hw
    · exact Or.inl (.close he hl)
    · exact Or.inr (mapW_close hw he)
  · refine Or.inr fun S T hL => ?_
    rw [legs_at he] at hL
    simp [ENode.legs, hlt] at hL

theorem srcOK_scalar {c : ℕ} (he : R.exprs[j]? = some (.scalar c a)) : Record.SrcOK K R j := by
  by_cases hlt : a < j
  · rcases ha hlt with hl | hw
    · exact Or.inl (.scalar he hl)
    · exact Or.inr (mapW_scalar hw he)
  · refine Or.inr fun S T hL => ?_
    rw [legs_at he] at hL
    simp [ENode.legs, hlt] at hL

theorem srcOK_bend {k : ℕ} (he : R.exprs[j]? = some (.bend a k)) : Record.SrcOK K R j := by
  by_cases hlt : a < j
  · rcases ha hlt with hl | hw
    · exact Or.inl (.bend he hl)
    · refine Or.inr fun S T hL => ?_
      rw [legs_at he] at hL
      simp only [ENode.legs, hlt, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hL
      obtain ⟨x, hx, c, hc, hcS⟩ := hL
      cases hcS
      obtain ⟨e, -⟩ := splitItems_spec' _ _ _ _ hc
      have := hw x.1 x.2 hx
      rw [e] at this
      exact this.of_append_right
  · refine Or.inr fun S T hL => ?_
    rw [legs_at he] at hL
    simp [ENode.legs, hlt] at hL

end Unary

/-! ## The map of a rotation -/

/-- **A side of the map of a rotation** at the node `i`, read in `R`. -/
def RSide (R : Record) (i k t : ℕ) : Prop :=
  t < i ∧ ∃ p, (R.program.word p).length = k ∧
    (R.exprs[t]? = some (.ident p) ∨ ∃ w, R.exprs[t]? = some (.transport p w true))

theorem rSide_of_rotSide {r : Record} (h : r.Extends R) {i k t : ℕ} (hs : r.RotSide i k t) (hi : i < r.exprs.length) :
    RSide R i k t := by
  obtain ⟨ht, p, hp, hk, hn⟩ := hs
  refine ⟨ht, p, by rw [extends_word h hp]; exact hk, ?_⟩
  rw [extends_getElem? h (show t < r.exprs.length by omega)]
  exact hn

/-- The items of a side of a rotation: the identity of `Q`, or the transport `β⁻¹` from a wire and `Q`. -/
theorem side_legs (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) {i k t : ℕ} (hs : RSide R i k t) :
    ∃ p, (R.program.word p).length = k ∧ ∃ T,
      (if t < i then R.exprLegs K t else none) = some ([Item.node p false], T) ∨
      ∃ w, (if t < i then R.exprLegs K t else none) = some ([Item.wire (K.wire w), Item.node p false], T) := by
  obtain ⟨ht, p, hk, hn | ⟨w, hn⟩⟩ := hs
  · refine ⟨p, hk, [Item.node p false], Or.inl ?_⟩
    rw [if_pos ht, legs_at hn]; rfl
  · have e : (if t < i then R.exprLegs K t else none) =
        some ([Item.wire (K.wire w), Item.node p false],
          kitItems R.program p true (K.transport (R.program.word p) w true).tgt) := by
      rw [if_pos ht, legs_at hn]
      simp only [ENode.legs, kitItems, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrot, List.length_cons]
      rw [show (R.program.word p).length + 1 - (R.program.word p).length = 1 by omega]
      rfl
    exact ⟨p, hk, _, Or.inr ⟨w, e⟩⟩

/-- The part of a side before the rotated letters is at most one displacement wire. -/
theorem side_cut {p k : ℕ} (hk : (R.program.word p).length = k) {x : List Item}
    (hx : x = [Item.node p false] ∨ ∃ w, x = [Item.wire (K.wire w), Item.node p false])
    {c : List Item × List Item} (hc : splitItems R.program ((itemsWord R.program x).length - k) x = some c) :
    WireSrc K R.program 1 c.1 := by
  obtain ⟨e, hl⟩ := splitItems_spec' _ _ _ _ hc
  rcases hx with rfl | ⟨w, rfl⟩
  · have hw : (itemsWord R.program [Item.node p false]).length = k := by
      simp [itemsWord, Item.word, hk]
    rw [hw, Nat.sub_self] at hl
    rcases c with ⟨c1, c2⟩
    match c1, e with
    | [], _ => exact wireSrc_nil K _ 1
    | [_], e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, -⟩ := e
        have : (itemsWord R.program [Item.node p false]).length = 0 := hl
        refine ⟨by omega, fun a ha => ?_⟩
        rw [List.length_eq_zero_iff] at this; rw [this] at ha; cases ha
    | _ :: _ :: _, e => simp at e
  · have hw : (itemsWord R.program [Item.wire (K.wire w), Item.node p false]).length = 1 + k := by
      simp [itemsWord, Item.word, hk]; omega
    rw [hw, Nat.add_sub_cancel] at hl
    rcases c with ⟨c1, c2⟩
    match c1, e with
    | [], _ => exact wireSrc_nil K _ 1
    | [_], e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, -⟩ := e
        exact wireSrc_of_word (w := [w]) (by simp [itemsWord, Item.word]) (by simp)
    | [_, _], e =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl, -⟩ := e
        have hk0 : k = 0 := by simp [itemsWord, Item.word, hk] at hl; omega
        have hp0 : R.program.word p = [] := List.length_eq_zero_iff.mp (hk.trans hk0)
        exact wireSrc_of_word (w := [w]) (by simp [itemsWord, Item.word, hp0]) (by simp)
    | _ :: _ :: _ :: _, e => simp at e

/-- **The map of a rotation has the wires of its two sides**: at most two displacement wires. -/
theorem mapW_rotMap (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q) {i tR tL m k : ℕ}
    (he : R.exprs[i]? = some (.rotMap tR tL m k)) (hR : RSide R i k tR) (hL : RSide R i k tL) :
    Record.MapW K R 2 i := by
  intro S T hLg
  rw [legs_at he] at hLg
  obtain ⟨pR, hkR, TR, hxR⟩ := side_legs hrot hR
  obtain ⟨pL, hkL, TL, hxL⟩ := side_legs hrot hL
  simp only [ENode.legs, Option.bind_eq_some_iff] at hLg
  obtain ⟨xR, hxR', xL, hxL', xJ, -, cJ, -, cR, hcR, cL, hc_l, cLt, -, cRt, -, hfin⟩ := hLg
  split_ifs at hfin
  simp only [Option.some.injEq, Prod.mk.injEq] at hfin
  obtain ⟨rfl, -⟩ := hfin
  have h1 : WireSrc K R.program 1 cR.1 := by
    refine side_cut hkR (x := xR.1) ?_ hcR
    rcases hxR with h | ⟨w, h⟩ <;> rw [h] at hxR' <;> cases hxR'
    · exact Or.inl rfl
    · exact Or.inr ⟨w, rfl⟩
  have h2 : WireSrc K R.program 1 cL.1 := by
    refine side_cut hkL (x := xL.1) ?_ hc_l
    rcases hxL with h | ⟨w, h⟩ <;> rw [h] at hxL' <;> cases hxL'
    · exact Or.inl rfl
    · exact Or.inr ⟨w, rfl⟩
  exact h1.append h2

/-! ## Nodes that are not critical -/

/-- **A node that is not critical is checked** when the earlier nodes are, given the sides of the maps of rotations
and the wire of the map `φ_ψ` of a detached tree. -/
theorem srcOK_of_not_critical (hrot : ∀ Q w, (K.transport Q w true).src = K.wire w :: Q)
    (hdet : ∀ t ws w, (K.detached t ws w).src = [K.wire w]) {j : ℕ} {e : ENode} (he : R.exprs[j]? = some e)
    (hc : ¬ ENode.Critical e) (hsides : ∀ tR tL m k, e = .rotMap tR tL m k → RSide R j k tR ∧ RSide R j k tL)
    (hlt : ∀ a, a < j → Record.SrcOK K R a) : Record.SrcOK K R j := by
  cases e with
  | fixed t s g =>
      have hs : s = [] := by simpa [ENode.Critical] using hc
      subst hs
      exact Or.inr ((mapW_fixed he (fun p hp => by cases hp)).mono (by simp))
  | fixedMap t s g =>
      have hs : s = [] := by simpa [ENode.Critical] using hc
      subst hs
      exact Or.inr ((mapW_fixedMap he (fun p hp => by cases hp)).mono (by simp))
  | cup p => exact Or.inr (mapW_cup he)
  | juxt a b => exact absurd trivial hc
  | placeCup p a i => exact srcOK_placeCup (hlt a) he
  | rotate a k => exact Or.inr (mapW_rotate he)
  | close a i p => exact srcOK_close (hlt a) he
  | apply m a => exact absurd trivial hc
  | scalar c a => exact srcOK_scalar (hlt a) he
  | transport p w inv => exact Or.inl (.transport he)
  | detached t w => exact Or.inr ((mapW_detached he hdet).mono (by omega))
  | mtensor a b => exact absurd trivial hc
  | mcomp a b => exact absurd trivial hc
  | bend a k => exact srcOK_bend (hlt a) he
  | ident p => exact Or.inl (.ident he)
  | rotMap tR tL m k =>
      obtain ⟨h1, h2⟩ := hsides tR tL m k rfl
      exact Or.inr ((mapW_rotMap hrot he h1 h2).mono (by omega))

end SymPlGH.Paper.Section14Composite
