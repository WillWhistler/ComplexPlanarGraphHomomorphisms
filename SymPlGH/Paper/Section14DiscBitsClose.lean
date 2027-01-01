module

public import SymPlGH.Paper.Section14DiscBitsBasic
public import SymPlGH.Paper.Section14RecordPlusRunsFlowBalance

/-!
# Marked wires through a crossing of a colour letter (Section 14.10, Lemma 14.55)

The crossing of a colour letter from the right of a port, `Y A → A Y` (`crossProgram`), marks `b ++ [0]` at its source
and `[0] ++ b` at its target (`bitRel_crossProgram`): the letters of `Y` pass, the colour letter is unmarked.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The crossing of a colour letter from the right of a port** marks the letters of the port as they pass and leaves
the colour letter unmarked. -/
theorem bitRel_crossProgram (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool} :
    BitRel (Cat.plusProgram ws) (Cat.crossProgram ws s c p) bs bt a ↔
      ∃ b : List Bool, b.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = b ++ [false] ∧
        bt = false :: b ∧ a = b.any id := by
  set W := Cat.plusProgram ws
  set m := (portWordAt W p).length with hmdef
  have hsrc : portWordAt W (Cat.catAddr ws p.1 p.2 s c true, false) = portWordAt W p ++ [Cat.colourLetter s c] := by
    simp only [portWordAt, Bool.false_eq_true, ite_false, W, Cat.word_catAddr ws p.1 hp, ite_true,
      word_portNode (Cat := Cat) (ws := ws) hp]
  have htgt : portWordAt W (Cat.catAddr ws p.1 p.2 s c false, false) = Cat.colourLetter s c :: portWordAt W p := by
    simp only [portWordAt, Bool.false_eq_true, ite_false, W, Cat.word_catAddr ws p.1 hp,
      word_portNode (Cat := Cat) (ws := ws) hp]
  have hnode := PlusCatalogue.node_catAddr (Cat := Cat) ws p.1 hp p.2 s c
  have hleaf : (W.word (Cat.leafAddr ws (Cat.colourLetter s c))).length = 1 := by
    simp [W, Cat.word_leafAddr ws _ (Cat.colourLetter_mem s c)]
  have hcont : ∀ j, j ≤ m → tableCont W (Cat.catAddr ws p.1 p.2 s c true, false) (m + 1) j = (j + m) % (m + 1) := by
    intro j _
    unfold tableCont
    simp only [Bool.false_eq_true, ite_false, W, hnode]
    rw [ite_eq_left_iff.mpr (fun h => absurd hleaf h), show j + (m + 1) - 1 = j + m by omega]
  have hlen : (portWordAt W (Cat.catAddr ws p.1 p.2 s c true, false)).length = m + 1 := by
    rw [hsrc, List.length_append]; rfl
  have hlent : (portWordAt W (Cat.catAddr ws p.1 p.2 s c false, false)).length = m + 1 := by
    rw [htgt, List.length_cons]
  have hpass : ∀ l j, j < m + 1 → (plusPasses W l (Cat.catAddr ws p.1 p.2 s c true, false)
      (Cat.catAddr ws p.1 p.2 s c false, false) j ↔ 0 < j) := by
    intro l j hj
    unfold plusPasses
    rw [hlen, hcont j (by omega)]
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, ?_⟩
      rw [show j + m = (j - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hc0 : tableCont W (Cat.catAddr ws p.1 p.2 s c true, false) (m + 1) 0 = m := by
    rw [hcont 0 (by omega)]; simp
  have hcj : ∀ j, 0 < j → j < m + 1 → tableCont W (Cat.catAddr ws p.1 p.2 s c true, false) (m + 1) j = j - 1 := by
    intro j h0 hj
    rw [hcont j (by omega), show j + m = (j - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  show BitRel W (.table Cat.crossLabel _ _) bs bt a ↔ _
  simp only [BitRel, TableBits, hlen, hlent, IsMarker, Bool.false_and, Bool.false_eq_true, false_implies, true_and]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, rfl⟩
    refine ⟨bs.take m, by simp; omega, ?_, ?_, ?_⟩
    · have h0 := (h3 0 (by omega)).2 (by rw [hpass _ 0 (by omega)]; omega)
      rw [hc0] at h0
      apply List.ext_getElem?
      intro i
      rcases Nat.lt_trichotomy i m with hi | rfl | hi
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]
      · rw [h0.2 (by omega), List.getElem?_append_right (by simp)]; simp [h1]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · apply List.ext_getElem?
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have h0 := (h3 0 (by omega)).2 (by rw [hpass _ 0 (by omega)]; omega)
        rw [h0.1]; rfl
      · by_cases him : i < m + 1
        · rw [(h3 i him).1 ((hpass _ i him).mpr hi), hcj i hi him]
          rw [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega)]
          rfl
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · have e1 : bs = bs.take m ++ [false] := by
        have h0 := (h3 0 (by omega)).2 (by rw [hpass _ 0 (by omega)]; omega)
        rw [hc0] at h0
        apply List.ext_getElem?
        intro i
        rcases Nat.lt_trichotomy i m with hi | rfl | hi
        · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hi]
        · rw [h0.2 (by omega), List.getElem?_append_right (by simp)]; simp [h1]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      have e2 : bt = false :: bs.take m := by
        apply List.ext_getElem?
        intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · have h0 := (h3 0 (by omega)).2 (by rw [hpass _ 0 (by omega)]; omega)
          rw [h0.1]; rfl
        · by_cases him : i < m + 1
          · rw [(h3 i him).1 ((hpass _ i him).mpr hi), hcj i hi him]
            rw [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_take_of_lt (by omega)]
            rfl
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      generalize bs.take m = b at e1 e2
      subst e1 e2
      simp
  · rintro ⟨b, hb, rfl, rfl, rfl⟩
    refine ⟨⟨by simp [hb], by simp [hb], fun j hj => ⟨fun hpj => ?_, fun hpj => ?_⟩⟩, by simp⟩
    · have hj0 := (hpass _ j hj).mp hpj
      rw [hcj j hj0 hj, show j = (j - 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)]
      simp
    · have hj0 : j = 0 := by by_contra h; exact hpj ((hpass _ j hj).mpr (by omega))
      subst hj0
      rw [hc0]
      refine ⟨rfl, fun _ => ?_⟩
      rw [List.getElem?_append_right (by omega)]; simp [hb]

/-- **The inverse crossing of a colour letter**, `A Y → Y A` (the crossing of the dual string between a cup and a
cap of the string): the cap forces the bits that the cup emits to be the incoming ones, so it marks `[0] ++ b` at
its source and `b ++ [0]` at its target. -/
theorem bitRel_crossPinv (s c : Bool) {p : ℕ × Bool} (hp : p.1 < Cat.n1 ws) {bs bt : List Bool} {a : Bool} :
    BitRel (Cat.plusProgram ws) (Cat.crossPinv ws s c p) bs bt a ↔
      ∃ b : List Bool, b.length = (portWordAt (Cat.plusProgram ws) p).length ∧ bs = false :: b ∧
        bt = b ++ [false] ∧ a = b.any id := by
  set W := Cat.plusProgram ws
  set m := (portWordAt W p).length with hmdef
  have hcp : (portWordAt W (Cat.colourPort ws s c)).length = 1 := by
    rw [word_colourPort (Cat := Cat) (ws := ws)]; rfl
  have hfl : (portWordAt W (p.1, !p.2)).length = m := portWordAt_flip_length W p
  unfold PlusCatalogue.crossPinv
  constructor
  · intro h
    obtain ⟨m₁, a₁, a₂, h1, h2, rfl⟩ := bitRel_comp_iff.mp h
    obtain ⟨b₁, b₂, c₁, c₂, a₃, a₄, rfl, rfl, hcup, h3, rfl⟩ := bitRel_tensor_iff.mp h1
    obtain ⟨rfl, ⟨u, hu, rfl⟩, rfl⟩ := bitRel_cup_iff.mp hcup
    obtain ⟨d₁, d₂, e₁, e₂, a₅, a₆, rfl, rfl, hi1, hi2, rfl⟩ := bitRel_tensor_iff.mp h3
    obtain ⟨he1, hd1, rfl⟩ := bitRel_identity_iff.mp hi1
    obtain ⟨he2, hd2, rfl⟩ := bitRel_identity_iff.mp hi2
    subst e₁ e₂
    obtain ⟨m₂, a₇, a₈, h4, h5, rfl⟩ := bitRel_comp_iff.mp h2
    obtain ⟨f₁, f₂, g₁, g₂, a₉, a₁₀, hm1, rfl, hi3, h6, rfl⟩ := bitRel_tensor_iff.mp h4
    obtain ⟨hg1, hf1, rfl⟩ := bitRel_identity_iff.mp hi3
    subst g₁
    obtain ⟨k₁, k₂, l₁, l₂, a₁₁, a₁₂, rfl, rfl, hcr, hi4, rfl⟩ := bitRel_tensor_iff.mp h6
    obtain ⟨w, hw, rfl, rfl, rfl⟩ := (bitRel_crossProgram s c (p := (p.1, !p.2)) hp).mp hcr
    obtain ⟨hl2, hk2, rfl⟩ := bitRel_identity_iff.mp hi4
    subst l₂
    obtain ⟨q₁, q₂, r₁, r₂, a₁₃, a₁₄, hm2, rfl, hi5, h7, rfl⟩ := bitRel_tensor_iff.mp h5
    obtain ⟨hr1, hq1, rfl⟩ := bitRel_identity_iff.mp hi5
    subst r₁
    obtain ⟨t₁, t₂, y₁, y₂, a₁₅, a₁₆, rfl, rfl, hi6, hcap, rfl⟩ := bitRel_tensor_iff.mp h7
    obtain ⟨hy1, ht1, rfl⟩ := bitRel_identity_iff.mp hi6
    subst y₁
    obtain ⟨rfl, ⟨v, hv, rfl⟩, rfl⟩ := bitRel_cap_iff.mp hcap
    rw [hfl] at hw
    -- the first middle
    simp only [List.append_assoc] at hm1
    have ef1 : u = f₁ := List.append_inj_left hm1 (by omega)
    subst ef1
    have r1 := List.append_inj_right hm1 rfl
    have ew : u.reverse = w := List.append_inj_left r1 (by simp; omega)
    subst ew
    have r2 := List.append_inj_right r1 rfl
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (show d₁.length = 1 by rw [hd1, hcp])
    simp only [List.singleton_append, List.cons.injEq] at r2
    obtain ⟨rfl, rfl⟩ := r2
    -- the second middle
    have eq1 : u = q₁ := List.append_inj_left hm2 (by omega)
    subst eq1
    have r3 := List.append_inj_right hm2 rfl
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp (show t₁.length = 1 by rw [ht1, hcp])
    simp only [List.cons_append, List.cons.injEq] at r3
    obtain ⟨rfl, r4⟩ := r3
    have ev : u.reverse = v.reverse := List.append_inj_left r4 (by simp; omega)
    have ek : d₂ = v := List.append_inj_right r4 (by simp; omega)
    rw [List.reverse_inj] at ev
    subst ev ek
    refine ⟨d₂, hu, rfl, by simp, ?_⟩
    simp only [List.any_append, List.any_reverse, List.any_cons, List.any_nil, id, Bool.or_false, Bool.false_or]
    generalize d₂.any id = z
    cases z <;> rfl
  · rintro ⟨b, hb, rfl, rfl, rfl⟩
    refine bitRel_comp_iff.mpr ⟨b ++ b.reverse ++ ([false] ++ b), _, _,
      bitRel_tensor_iff.mpr ⟨[], [false] ++ b, b ++ b.reverse, [false] ++ b, _, _, rfl, rfl,
        bitRel_cup_iff.mpr ⟨rfl, ⟨b, hb, rfl⟩, rfl⟩,
        bitRel_tensor_iff.mpr ⟨[false], b, [false], b, _, _, rfl, rfl, bitRel_identity_self (by rw [hcp]; rfl),
          bitRel_identity_self hb, rfl⟩, rfl⟩,
      bitRel_comp_iff.mpr ⟨b ++ ((false :: b.reverse) ++ b), _, _,
        bitRel_tensor_iff.mpr ⟨b, b.reverse ++ [false] ++ b, b, (false :: b.reverse) ++ b, _, _, by simp, rfl,
          bitRel_identity_self hb,
          bitRel_tensor_iff.mpr ⟨b.reverse ++ [false], b, false :: b.reverse, b, _, _, rfl, rfl,
            (bitRel_crossProgram s c (p := (p.1, !p.2)) hp).mpr ⟨b.reverse, by rw [List.length_reverse, hb]; exact hfl.symm, rfl, rfl, rfl⟩,
            bitRel_identity_self hb, rfl⟩, rfl⟩,
        bitRel_tensor_iff.mpr ⟨b, [false] ++ (b.reverse ++ b), b, [false] ++ [], _, _, by simp, by simp,
          bitRel_identity_self hb,
          bitRel_tensor_iff.mpr ⟨[false], b.reverse ++ b, [false], [], _, _, rfl, rfl,
            bitRel_identity_self (by rw [hcp]; rfl), bitRel_cap_iff.mpr ⟨rfl, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        rfl⟩, ?_⟩
    simp only [List.any_append, List.any_reverse, List.any_cons, List.any_nil, id, Bool.or_false, Bool.false_or]
    generalize b.any id = z
    cases z <;> rfl

end SymPlGH.Paper.Section14Composite
