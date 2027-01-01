module

public import SymPlGH.Even.Direct.TerminalEnds

/-!
# Every circle of a recipe passes a cap

Lemma 14.23 (a strand is a maximal path of one letter through the continuations,
or it is a circle) and Lemma 14.34 (a circle inside an owner is cut at a read cap).

The atoms of a recipe sit at levels, those of the second arm of a composite above those of the first (`Expr.addrLevel`),
and every end of a letter has a place in the flow through its atom (`Expr.endPlace`): the source side, the inside of an
input, the inside of an output, the target side. Across the middle word of a composite a strand moves between the target
side of a lower atom and the source side of a higher one, and inside a table between an input and an output or between
two outputs (`Expr.joinPartner_place`). A strand moving up keeps moving up until it meets a cap, the only atom it leaves
on the side it entered; so a circle, which cannot move up for ever, passes a cap (`Expr.exists_cap_of_inner`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- The number of levels of the atoms of a recipe. -/
def levels : SymPlGH.Record.Direct.Expr → ℕ
  | .comp f g => levels f + levels g
  | .tensor f g => max (levels f) (levels g)
  | _ => 1

/-- **The level of the atom reading an address** in a recipe whose lowest atoms are at level `b`: the atoms of the
second arm of a composite above those of the first. -/
def addrLevel : SymPlGH.Record.Direct.Expr → ℕ → ℕ → ℕ
  | .comp f g, b, a => if a ∈ f.addresses then addrLevel f b a else addrLevel g (b + levels f) a
  | .tensor f g, b, a => if a ∈ f.addresses then addrLevel f b a else addrLevel g b a
  | _, b, _ => b

/-- **The place of an end in the flow through its atom**: the source side `0`, the inside of an input `1`, the inside of
an output `2`, the target side `3`. -/
def endPlace : SymPlGH.Record.Direct.Expr → (ℕ × ℕ) × Bool → ℕ
  | .coupon _ s _, e => if e.1.1 = s then (if e.2 then 1 else 0) else (if e.2 then 3 else 2)
  | .identity _, e => if e.2 then 3 else 0
  | .cup _, _ => 3
  | .cap _, _ => 0
  | .comp f g, e => if e.1.1 ∈ f.addresses then endPlace f e else endPlace g e
  | .tensor f g, e => if e.1.1 ∈ f.addresses then endPlace f e else endPlace g e

/-- The atoms of a recipe lie between its lowest level and its levels above. -/
theorem addrLevel_bounds : ∀ (r : SymPlGH.Record.Direct.Expr) (b a : ℕ), a ∈ r.addresses →
    b ≤ addrLevel r b a ∧ addrLevel r b a < b + levels r
  | .coupon _ _ _, b, _, _ => ⟨le_rfl, by simp [addrLevel, levels]⟩
  | .identity _, b, _, _ => ⟨le_rfl, by simp [addrLevel, levels]⟩
  | .cup _, b, _, _ => ⟨le_rfl, by simp [addrLevel, levels]⟩
  | .cap _, b, _, _ => ⟨le_rfl, by simp [addrLevel, levels]⟩
  | .comp f g, b, a, ha => by
      simp only [addrLevel, levels]
      by_cases hf : a ∈ f.addresses
      · simp only [hf, ↓reduceIte]
        have := addrLevel_bounds f b a hf
        omega
      · simp only [hf, ↓reduceIte]
        have hg : a ∈ g.addresses := by
          rcases List.mem_append.mp ha with h | h
          · exact absurd h hf
          · exact h
        have := addrLevel_bounds g (b + levels f) a hg
        omega
  | .tensor f g, b, a, ha => by
      simp only [addrLevel, levels]
      by_cases hf : a ∈ f.addresses
      · simp only [hf, ↓reduceIte]
        have := addrLevel_bounds f b a hf
        have := le_max_left (levels f) (levels g)
        omega
      · simp only [hf, ↓reduceIte]
        have hg : a ∈ g.addresses := by
          rcases List.mem_append.mp ha with h | h
          · exact absurd h hf
          · exact h
        have := addrLevel_bounds g b a hg
        have := le_max_right (levels f) (levels g)
        omega

/-- The atoms of the source of a recipe are at its lowest level, on their source side. -/
theorem srcEnds_place : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ b, ∀ e ∈ srcEnds ws r,
    addrLevel r b e.1.1 = b ∧ endPlace r e = 0
  | .coupon _ s _, _, b, e, he => by
      simp only [srcEnds, srcPos, List.mem_map] at he
      obtain ⟨x, hx, rfl⟩ := he
      have := ((mem_posWord ws).mp hx).1
      simp [addrLevel, endPlace, this]
  | .identity _, _, b, e, he => by
      simp only [srcEnds, srcPos, List.mem_map] at he
      obtain ⟨x, -, rfl⟩ := he
      simp [addrLevel, endPlace]
  | .cup _, _, _, e, he => by simp [srcEnds, srcPos] at he
  | .cap _, _, b, e, _ => by simp [addrLevel, endPlace]
  | .comp f g, hnd, b, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hpf := mem_positions_of_srcEnds ws (r := f) he
      have hmf : e.1.1 ∈ f.addresses := addr_of_mem_positions ws hpf
      have := srcEnds_place f hf b e he
      simp only [addrLevel, endPlace, hmf, ↓reduceIte]
      exact this
  | .tensor f g, hnd, b, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have he' : e ∈ srcEnds ws f ++ srcEnds ws g := he
      rcases List.mem_append.mp he' with he | he
      · have hmf : e.1.1 ∈ f.addresses := addr_of_mem_positions ws (mem_positions_of_srcEnds ws he)
        simp only [addrLevel, endPlace, hmf, ↓reduceIte]
        exact srcEnds_place f hf b e he
      · have hmg : e.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_srcEnds ws he)
        have hmf : e.1.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hmg
        simp only [addrLevel, endPlace, hmf, ↓reduceIte]
        exact srcEnds_place g hg b e he

/-- The atoms of the target of a recipe are on their target side. -/
theorem tgtEnds_place : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ e ∈ tgtEnds ws r,
    endPlace r e = 3
  | .coupon _ s t, hnd, e, he => by
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      simp only [tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at he
      obtain ⟨x, hx, rfl⟩ := he
      have := ((mem_posWord ws).mp hx).1
      simp [endPlace, this, hst.symm]
  | .identity _, _, e, he => by
      simp only [tgtEnds, tgtPos, List.map_map, List.mem_map, Function.comp_apply] at he
      obtain ⟨x, -, rfl⟩ := he
      simp [endPlace]
  | .cup _, _, e, _ => by simp [endPlace]
  | .cap _, _, e, he => by simp [tgtEnds, tgtPos] at he
  | .comp f g, hnd, e, he => by
      have hg := (List.nodup_append.mp hnd).2.1
      have hpg := mem_positions_of_tgtEnds ws (r := g) he
      have hmg : e.1.1 ∈ g.addresses := addr_of_mem_positions ws hpg
      have hmf : e.1.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hmg
      simp only [endPlace, hmf, ↓reduceIte]
      exact tgtEnds_place g hg e he
  | .tensor f g, hnd, e, he => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      have he' : e ∈ tgtEnds ws f ++ tgtEnds ws g := by simpa [tgtEnds, tgtPos] using he
      rcases List.mem_append.mp he' with he | he
      · have hmf : e.1.1 ∈ f.addresses := addr_of_mem_positions ws (mem_positions_of_tgtEnds ws he)
        simp only [endPlace, hmf, ↓reduceIte]
        exact tgtEnds_place f hf e he
      · have hmg : e.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_tgtEnds ws he)
        have hmf : e.1.1 ∉ f.addresses := fun h => List.disjoint_of_nodup_append hnd h hmg
        simp only [endPlace, hmf, ↓reduceIte]
        exact tgtEnds_place g hg e he

/-- **The places of the two ends of a letter**: an input `0, 1`, an output `2, 3`, an identity `0, 3`, a read cup
`3, 3`, a read cap `0, 0`. -/
theorem letter_places : ∀ (r : SymPlGH.Record.Direct.Expr) (x : ℕ × ℕ),
    (endPlace r (x, false) = 0 ∧ endPlace r (x, true) = 1) ∨ (endPlace r (x, false) = 2 ∧ endPlace r (x, true) = 3) ∨
      (endPlace r (x, false) = 0 ∧ endPlace r (x, true) = 3) ∨
        (endPlace r (x, false) = 3 ∧ endPlace r (x, true) = 3) ∨ (endPlace r (x, false) = 0 ∧ endPlace r (x, true) = 0)
  | .coupon _ s _, x => by
      by_cases hs : x.1 = s
      · left
        simp [endPlace, hs]
      · right; left
        simp [endPlace, hs]
  | .identity _, _ => by right; right; left; simp [endPlace]
  | .cup _, _ => by right; right; right; left; simp [endPlace]
  | .cap _, _ => by right; right; right; right; simp [endPlace]
  | .comp f g, x => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte]
        exact letter_places f x
      · simp only [endPlace, hf, ↓reduceIte]
        exact letter_places g x
  | .tensor f g, x => by
      by_cases hf : x.1 ∈ f.addresses
      · simp only [endPlace, hf, ↓reduceIte]
        exact letter_places f x
      · simp only [endPlace, hf, ↓reduceIte]
        exact letter_places g x

/-- **The places of two partners through a join** (Section 14): across the middle word of a
composite, the target side of
a lower atom and the source side of a higher one; inside a table, an input and an output, or two outputs. -/
theorem joinPartner_place : ∀ (r : SymPlGH.Record.Direct.Expr), r.addresses.Nodup → ∀ (b : ℕ)
    {e e' : (ℕ × ℕ) × Bool}, joinPartner ws listOne tsrc r e = some e' →
    (endPlace r e = 3 ∧ endPlace r e' = 0 ∧ addrLevel r b e.1.1 < addrLevel r b e'.1.1) ∨
      (endPlace r e = 0 ∧ endPlace r e' = 3 ∧ addrLevel r b e'.1.1 < addrLevel r b e.1.1) ∨
        (addrLevel r b e.1.1 = addrLevel r b e'.1.1 ∧ ((endPlace r e = 1 ∧ endPlace r e' = 2) ∨
          (endPlace r e = 2 ∧ endPlace r e' = 1) ∨ (endPlace r e = 2 ∧ endPlace r e' = 2)))
  | .coupon l s t, hnd, b, e, e', h => by
      have hst : s ≠ t := by simp [addresses] at hnd; exact hnd
      right; right
      refine ⟨rfl, ?_⟩
      obtain ⟨⟨x1, x2⟩, c⟩ := e
      simp only [joinPartner] at h
      split_ifs at h with hl h1 h2
      · obtain ⟨rfl, rfl, -⟩ := h1
        split at h
        · split_ifs at h with h3 h4
          · obtain rfl := Option.some.inj h
            right; left
            simp [endPlace, hst.symm]
          · obtain rfl := Option.some.inj h
            right; right
            simp [endPlace, hst.symm]
        · exact absurd h (by simp)
      · obtain ⟨rfl, rfl, -⟩ := h2
        obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.mp h
        left
        simp [endPlace, hst.symm]
  | .identity _, _, _, _, _, h => by simp [joinPartner] at h
  | .cup _, _, _, _, _, h => by simp [joinPartner] at h
  | .cap _, _, _, _, _, h => by simp [joinPartner] at h
  | .comp f g, hnd, b, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_comp] at h
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨hp1, hp2⟩ := joinPartner_mem ws listOne tsrc f hfe
          have m1 := addr_of_mem_positions ws hp1
          have m2 := addr_of_mem_positions ws hp2
          simp only [endPlace, addrLevel, m1, m2, ↓reduceIte]
          exact joinPartner_place f hf b hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          cases hge : joinPartner ws listOne tsrc g e with
          | some e₂ =>
              rw [hge, Option.orElse_some, Option.some.injEq] at h
              subst h
              obtain ⟨hp1, hp2⟩ := joinPartner_mem ws listOne tsrc g hge
              have m1 := addr_of_mem_positions ws hp1
              have m2 := addr_of_mem_positions ws hp2
              have n1 : e.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m1
              have n2 : e₂.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m2
              simp only [endPlace, addrLevel, n1, n2, ↓reduceIte]
              exact joinPartner_place g hg (b + levels f) hge
          | none =>
              rw [hge, Option.orElse_none] at h
              split_ifs at h with h1 h2
              · -- up across the middle word
                have he' : e' ∈ srcEnds ws g := List.mem_of_getElem? h
                have m1 : e.1.1 ∈ f.addresses := addr_of_mem_positions ws (mem_positions_of_tgtEnds ws h1)
                have m2 : e'.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_srcEnds ws he')
                have n2 : e'.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m2
                have p1 := tgtEnds_place ws f hf e h1
                obtain ⟨l2, p2⟩ := srcEnds_place ws g hg (b + levels f) e' he'
                have b1 := (addrLevel_bounds f b e.1.1 m1).2
                left
                simp only [endPlace, addrLevel, m1, n2, ↓reduceIte]
                exact ⟨p1, p2, by omega⟩
              · -- down across the middle word
                have he' : e' ∈ tgtEnds ws f := List.mem_of_getElem? h
                have m1 : e.1.1 ∈ g.addresses := addr_of_mem_positions ws (mem_positions_of_srcEnds ws h2)
                have m2 : e'.1.1 ∈ f.addresses := addr_of_mem_positions ws (mem_positions_of_tgtEnds ws he')
                have n1 : e.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m1
                have p2 := tgtEnds_place ws f hf e' he'
                obtain ⟨l1, p1⟩ := srcEnds_place ws g hg (b + levels f) e h2
                have b2 := (addrLevel_bounds f b e'.1.1 m2).2
                right; left
                simp only [endPlace, addrLevel, n1, m2, ↓reduceIte]
                exact ⟨p1, p2, by omega⟩
  | .tensor f g, hnd, b, e, e', h => by
      have hf := (List.nodup_append.mp hnd).1
      have hg := (List.nodup_append.mp hnd).2.1
      rw [joinPartner_tensor] at h
      cases hfe : joinPartner ws listOne tsrc f e with
      | some e₁ =>
          rw [hfe, Option.orElse_some, Option.some.injEq] at h
          subst h
          obtain ⟨hp1, hp2⟩ := joinPartner_mem ws listOne tsrc f hfe
          have m1 := addr_of_mem_positions ws hp1
          have m2 := addr_of_mem_positions ws hp2
          simp only [endPlace, addrLevel, m1, m2, ↓reduceIte]
          exact joinPartner_place f hf b hfe
      | none =>
          rw [hfe, Option.orElse_none] at h
          obtain ⟨hp1, hp2⟩ := joinPartner_mem ws listOne tsrc g h
          have m1 := addr_of_mem_positions ws hp1
          have m2 := addr_of_mem_positions ws hp2
          have n1 : e.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m1
          have n2 : e'.1.1 ∉ f.addresses := fun hm => List.disjoint_of_nodup_append hnd hm m2
          simp only [endPlace, addrLevel, n1, n2, ↓reduceIte]
          exact joinPartner_place g hg b h

/-- The height of an end: four places for every level. -/
def endHeight (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) : ℕ :=
  4 * addrLevel r 0 e.1.1 + endPlace r e

/-- A state of a walk about to rise: through the letter from its source side or the inside of an output, or through a
join from the inside of an input or the target side. -/
def Rising (r : SymPlGH.Record.Direct.Expr) (e : (ℕ × ℕ) × Bool) (u : Bool) : Prop :=
  if u then endPlace r e = 0 ∨ endPlace r e = 2 else endPlace r e = 1 ∨ endPlace r e = 3

/-- **Every circle of a recipe passes a cap** (Lemmas 14.23 and 14.34): a strand all of whose ends have partners
through
joins meets a letter both of whose ends are on the source side of its atom. -/
theorem exists_cap_of_inner {r : SymPlGH.Record.Direct.Expr} (hnd : r.addresses.Nodup) {x : ℕ × ℕ}
    (hx : x ∈ positions ws r)
    (hin : ∀ y, Linked ws listOne tsrc r x y → ∀ b, joinPartner ws listOne tsrc r (y, b) ≠ none) :
    ∃ z, Linked ws listOne tsrc r x z ∧ endPlace r (z, false) = 0 ∧ endPlace r (z, true) = 0 := by
  by_contra hno
  push Not at hno
  have hlinked : ∀ {e e' : (ℕ × ℕ) × Bool}, joinPartner ws listOne tsrc r e = some e' →
      Linked ws listOne tsrc r e.1 e'.1 := by
    intro e e' h
    obtain ⟨φ, hJ, -⟩ := joinPartner_joins ws listOne tsrc r h
    rcases hJ with hJ | hJ
    · exact Relation.EqvGen.rel _ _ ⟨φ, hJ⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨φ, hJ⟩)
  -- no letter of the class is a read cap
  have hnocap : ∀ z, Linked ws listOne tsrc r x z → endPlace r (z, false) = 0 → endPlace r (z, true) = 0 → False :=
    fun z hz h1 h2 => hno z hz h1 h2
  -- a letter of the class rising through its two ends
  obtain ⟨y, hxy, hy, hyp⟩ : ∃ y, Linked ws listOne tsrc r x y ∧ endPlace r (y, false) < endPlace r (y, true) ∧
      y ∈ positions ws r := by
    rcases letter_places r x with h | h | h | h | h
    · exact ⟨x, Relation.EqvGen.refl _, by omega, hx⟩
    · exact ⟨x, Relation.EqvGen.refl _, by omega, hx⟩
    · exact ⟨x, Relation.EqvGen.refl _, by omega, hx⟩
    · -- a read cup: its target side meets the source side of an atom above
      obtain ⟨e', he'⟩ := Option.ne_none_iff_exists'.mp (hin x (Relation.EqvGen.refl _) true)
      have hxz : Linked ws listOne tsrc r x e'.1 := hlinked he'
      have hpz : e'.1 ∈ positions ws r := (joinPartner_mem ws listOne tsrc r he').2
      rcases joinPartner_place ws listOne tsrc r hnd 0 he' with ⟨-, h2, -⟩ | ⟨h1, -, -⟩ | ⟨-, h3⟩
      · obtain ⟨z, c⟩ := e'
        simp only at h2 hxz hpz
        cases c
        · rcases letter_places r z with h' | h' | h' | h' | h'
          · exact ⟨z, hxz, by omega, hpz⟩
          · omega
          · exact ⟨z, hxz, by omega, hpz⟩
          · omega
          · exact absurd (hnocap z hxz h'.1 h'.2) id
        · rcases letter_places r z with h' | h' | h' | h' | h'
          · omega
          · omega
          · omega
          · omega
          · exact absurd (hnocap z hxz h'.1 h'.2) id
      · omega
      · omega
    · exact absurd (hnocap x (Relation.EqvGen.refl _) h.1 h.2) id
  -- the walk from the source end of that letter rises at every step
  have key : ∀ k, ∃ e u, pairSeq (endPartner ws listOne tsrc r) k ((y, false), true) = some (e, u) ∧
      Linked ws listOne tsrc r x e.1 ∧ Rising r e u ∧ endHeight r (y, false) + k ≤ endHeight r e ∧
        e.1 ∈ positions ws r := by
    intro k
    induction k with
    | zero =>
        refine ⟨(y, false), true, rfl, hxy, ?_, le_rfl, hyp⟩
        show endPlace r (y, false) = 0 ∨ endPlace r (y, false) = 2
        rcases letter_places r y with h | h | h | h | h <;> omega
    | succ k ih =>
        obtain ⟨e, u, hk, hl, hr, hh, hp⟩ := ih
        cases u
        · -- a join step from the inside of an input or the target side
          have hr' : endPlace r e = 1 ∨ endPlace r e = 3 := hr
          obtain ⟨e', he'⟩ : ∃ e', joinPartner ws listOne tsrc r e = some e' :=
            Option.ne_none_iff_exists'.mp (hin e.1 hl e.2)
          have hl' : Linked ws listOne tsrc r x e'.1 := Relation.EqvGen.trans _ _ _ hl (hlinked he')
          have hp' : e'.1 ∈ positions ws r := (joinPartner_mem ws listOne tsrc r he').2
          have hh' : endHeight r (y, false) + k ≤ 4 * addrLevel r 0 e.1.1 + endPlace r e := hh
          refine ⟨e', true, pairSeq_succ_of _ hk (by simp [pairStep, endPartner, he']), hl', ?_, ?_, hp'⟩
          · show endPlace r e' = 0 ∨ endPlace r e' = 2
            rcases joinPartner_place ws listOne tsrc r hnd 0 he' with ⟨h1, h2, -⟩ | ⟨h1, -, -⟩ |
              ⟨-, ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> omega
          · show endHeight r (y, false) + (k + 1) ≤ 4 * addrLevel r 0 e'.1.1 + endPlace r e'
            rcases joinPartner_place ws listOne tsrc r hnd 0 he' with ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩ |
              ⟨h3, ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> omega
        · -- a letter step from the source side or the inside of an output
          have hr' : endPlace r e = 0 ∨ endPlace r e = 2 := hr
          obtain ⟨z, c⟩ := e
          have hc : c = false := by
            cases c
            · rfl
            · exfalso
              rcases letter_places r z with h' | h' | h' | h' | h'
              · omega
              · omega
              · omega
              · omega
              · exact hnocap z hl h'.1 h'.2
          subst hc
          have hh' : endHeight r (y, false) + k ≤ 4 * addrLevel r 0 z.1 + endPlace r (z, false) := hh
          refine ⟨(z, true), false, pairSeq_succ_of _ hk (by simp [pairStep, endPartner]), hl, ?_, ?_, hp⟩
          · show endPlace r (z, true) = 1 ∨ endPlace r (z, true) = 3
            rcases letter_places r z with h' | h' | h' | h' | h'
            · omega
            · omega
            · omega
            · omega
            · exact absurd (hnocap z hl h'.1 h'.2) id
          · show endHeight r (y, false) + (k + 1) ≤ 4 * addrLevel r 0 z.1 + endPlace r (z, true)
            rcases letter_places r z with h' | h' | h' | h' | h'
            · omega
            · omega
            · omega
            · omega
            · exact absurd (hnocap z hl h'.1 h'.2) id
  -- but the heights are bounded
  obtain ⟨e, u, -, -, -, hh, hp⟩ := key (4 * levels r)
  have hlev := (addrLevel_bounds r 0 e.1.1 (addr_of_mem_positions ws hp)).2
  have hpl : endPlace r e ≤ 3 := by
    obtain ⟨z, c⟩ := e
    cases c <;> rcases letter_places r z with h' | h' | h' | h' | h' <;> omega
  have hh' : endHeight r (y, false) + 4 * levels r ≤ 4 * addrLevel r 0 e.1.1 + endPlace r e := hh
  omega

end Expr

end SymPlGH.Record.Direct
