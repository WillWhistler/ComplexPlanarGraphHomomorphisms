module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivWalkLiveCtxCoords
public import SymPlGH.Paper.Section14RecordZstarGateSound

/-!
# The carriers of a turn coordinate stand at one leaf (Section 14.10, Lemma 14.47; proof of Lemma 14.23)

When at every leaf reading slots the letters carrying turn coordinates carry coordinates among the turn slots of the
leaf, a letter carrying a turn coordinate at a leaf reading slots (`CarrierAt`) carries a coordinate among the turn
slots of the expression (`turnLetters_carrier_range`), and two such letters carrying one coordinate stand at one leaf
with that coordinate (`turnLetters_carrier_leaf`). At a read cup, a read cap or a table carrying one slot per letter,
a coordinate is carried by one letter (`turnLetters_cup_inj`, `turnLetters_cap_inj`, `turnLetters_table_inj`); so
there the carrier of a coordinate is unique (`carrier_unique`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Carriers

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ))

theorem leafCount_of_mem_leavesFrom : ∀ (c : CExpr R₀.signature) (o : ℕ) {e : ℕ × CExpr R₀.signature},
    e ∈ leavesFrom c o → leafCount e.2 = 1
  | .comp f g, o, e, h => by
      rcases List.mem_append.mp h with h | h
      · exact leafCount_of_mem_leavesFrom f _ h
      · exact leafCount_of_mem_leavesFrom g _ h
  | .tensor f g, o, e, h => by
      rcases List.mem_append.mp h with h | h
      · exact leafCount_of_mem_leavesFrom f _ h
      · exact leafCount_of_mem_leavesFrom g _ h
  | .occ _, _, e, h | .read _, _, e, h | .select _, _, e, h | .table _ _ _, _, e, h | .identity _, _, e, h
  | .cup _, _, e, h | .cap _, _, e, h => by
      simp only [leavesFrom, List.mem_singleton] at h
      subst h; rfl

/-- **A leaf reading slots**: no cap whose expansion reads no slot. -/
def LeafReads (e : CExpr R₀.signature) : Prop :=
  ∀ q, e = .cap q → turnCoords X letterCup ws (.cap q) ≠ []

/-- **The letters of a leaf carry coordinates among its turn slots.** -/
def LeafTurnsIn (e : CExpr R₀.signature) : Prop :=
  ∀ (tb o : ℕ) (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns e tb o →
    k < tb + nTurns X ws letterCup e

variable {X ws letterCup tabTurns}

theorem leafReads_of_carrier {c : CExpr R₀.signature} {o p : ℕ} {e : CExpr R₀.signature}
    (he : (p, e) ∈ leavesFrom c o) {x : ℕ × ℕ} (hx : x.1 = p)
    (hc : ∀ q, (x.1, CExpr.cap q) ∈ leavesFrom c o → turnCoords X letterCup ws (.cap q) ≠ []) :
    LeafReads X ws letterCup e := by
  intro q hq
  subst hq
  exact hc q (hx ▸ he)

/-- **A letter carrying a turn coordinate at a leaf reading slots carries one of the turn slots of the
expression.** -/
theorem turnLetters_carrier_range : ∀ (c : CExpr R₀.signature) (tb o : ℕ),
    (∀ p e, (p, e) ∈ leavesFrom c o → LeafReads X ws letterCup e → LeafTurnsIn X ws letterCup tabTurns e) →
    ∀ (x : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      (∀ q, (x.1, CExpr.cap q) ∈ leavesFrom c o → turnCoords X letterCup ws (.cap q) ≠ []) →
      tb ≤ k ∧ k < tb + nTurns X ws letterCup c
  | .comp f g, tb, o, hl, x, k, h, hc => by
      rw [Evaluation.Odd.Record.nTurns_comp]
      rcases List.mem_append.mp h with h | h
      · have := turnLetters_carrier_range f tb o (fun p e he => hl p e (List.mem_append_left _ he)) x k h
          (fun q hq => hc q (List.mem_append_left _ hq))
        omega
      · have := turnLetters_carrier_range g _ _ (fun p e he => hl p e (List.mem_append_right _ he)) x k h
          (fun q hq => hc q (List.mem_append_right _ hq))
        omega
  | .tensor f g, tb, o, hl, x, k, h, hc => by
      rw [nTurns_tensor]
      rcases List.mem_append.mp h with h | h
      · have := turnLetters_carrier_range f tb o (fun p e he => hl p e (List.mem_append_left _ he)) x k h
          (fun q hq => hc q (List.mem_append_left _ hq))
        omega
      · have := turnLetters_carrier_range g _ _ (fun p e he => hl p e (List.mem_append_right _ he)) x k h
          (fun q hq => hc q (List.mem_append_right _ hq))
        omega
  | .cup q, tb, o, hl, x, k, h, hc => by
      have hb := turnLetters_bounds_gen X ws letterCup tabTurns _ tb o x k h
      have hm : (o, CExpr.cup (S := R₀.signature) q) ∈ leavesFrom (CExpr.cup q) o := by simp [leavesFrom]
      exact ⟨hb.2.2, hl o _ hm (leafReads_of_carrier hm (by simp [leafCount] at hb; omega) hc) tb o x k h⟩
  | .cap q, tb, o, hl, x, k, h, hc => by
      have hb := turnLetters_bounds_gen X ws letterCup tabTurns _ tb o x k h
      have hm : (o, CExpr.cap (S := R₀.signature) q) ∈ leavesFrom (CExpr.cap q) o := by simp [leavesFrom]
      exact ⟨hb.2.2, hl o _ hm (leafReads_of_carrier hm (by simp [leafCount] at hb; omega) hc) tb o x k h⟩
  | .table l s t, tb, o, hl, x, k, h, hc => by
      have hb := turnLetters_bounds_gen X ws letterCup tabTurns _ tb o x k h
      have hm : (o, CExpr.table (S := R₀.signature) l s t) ∈ leavesFrom (CExpr.table l s t) o := by simp [leavesFrom]
      exact ⟨hb.2.2, hl o _ hm (leafReads_of_carrier hm (by simp [leafCount] at hb; omega) hc) tb o x k h⟩
  | .occ _, _, _, _, _, _, h, _ | .read _, _, _, _, _, _, h, _ | .select _, _, _, _, _, _, h, _
  | .identity _, _, _, _, _, _, h, _ => by simp [turnLetters] at h

/-- **Two letters carrying one turn coordinate at leaves reading slots stand at one leaf** with that coordinate. -/
theorem turnLetters_carrier_leaf : ∀ (c : CExpr R₀.signature) (tb o : ℕ),
    (∀ p e, (p, e) ∈ leavesFrom c o → LeafReads X ws letterCup e → LeafTurnsIn X ws letterCup tabTurns e) →
    ∀ (x x' : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      (x', k) ∈ turnLetters X ws letterCup tabTurns c tb o →
      (∀ q, (x.1, CExpr.cap q) ∈ leavesFrom c o → turnCoords X letterCup ws (.cap q) ≠ []) →
      (∀ q, (x'.1, CExpr.cap q) ∈ leavesFrom c o → turnCoords X letterCup ws (.cap q) ≠ []) →
      ∃ p e tbE, (p, e) ∈ leavesFrom c o ∧ (x, k) ∈ turnLetters X ws letterCup tabTurns e tbE p ∧
        (x', k) ∈ turnLetters X ws letterCup tabTurns e tbE p
  | .comp f g, tb, o, hl, x, x', k, h, h', hc, hc' => by
      have hlf : ∀ p e, (p, e) ∈ leavesFrom f o → LeafReads X ws letterCup e →
          LeafTurnsIn X ws letterCup tabTurns e := fun p e he => hl p e (List.mem_append_left _ he)
      have hlg : ∀ p e, (p, e) ∈ leavesFrom g (o + leafCount f) → LeafReads X ws letterCup e →
          LeafTurnsIn X ws letterCup tabTurns e := fun p e he => hl p e (List.mem_append_right _ he)
      rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h' with h' | h'
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnLetters_carrier_leaf f tb o hlf x x' k h h'
          (fun q hq => hc q (List.mem_append_left _ hq)) (fun q hq => hc' q (List.mem_append_left _ hq))
        exact ⟨p, e, tbE, List.mem_append_left _ h1, h2, h3⟩
      · have := turnLetters_carrier_range f tb o hlf x k h (fun q hq => hc q (List.mem_append_left _ hq))
        have := turnLetters_carrier_range g _ _ hlg x' k h' (fun q hq => hc' q (List.mem_append_right _ hq))
        omega
      · have := turnLetters_carrier_range f tb o hlf x' k h' (fun q hq => hc' q (List.mem_append_left _ hq))
        have := turnLetters_carrier_range g _ _ hlg x k h (fun q hq => hc q (List.mem_append_right _ hq))
        omega
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnLetters_carrier_leaf g _ _ hlg x x' k h h'
          (fun q hq => hc q (List.mem_append_right _ hq)) (fun q hq => hc' q (List.mem_append_right _ hq))
        exact ⟨p, e, tbE, List.mem_append_right _ h1, h2, h3⟩
  | .tensor f g, tb, o, hl, x, x', k, h, h', hc, hc' => by
      have hlf : ∀ p e, (p, e) ∈ leavesFrom f o → LeafReads X ws letterCup e →
          LeafTurnsIn X ws letterCup tabTurns e := fun p e he => hl p e (List.mem_append_left _ he)
      have hlg : ∀ p e, (p, e) ∈ leavesFrom g (o + leafCount f) → LeafReads X ws letterCup e →
          LeafTurnsIn X ws letterCup tabTurns e := fun p e he => hl p e (List.mem_append_right _ he)
      rcases List.mem_append.mp h with h | h <;> rcases List.mem_append.mp h' with h' | h'
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnLetters_carrier_leaf f tb o hlf x x' k h h'
          (fun q hq => hc q (List.mem_append_left _ hq)) (fun q hq => hc' q (List.mem_append_left _ hq))
        exact ⟨p, e, tbE, List.mem_append_left _ h1, h2, h3⟩
      · have := turnLetters_carrier_range f tb o hlf x k h (fun q hq => hc q (List.mem_append_left _ hq))
        have := turnLetters_carrier_range g _ _ hlg x' k h' (fun q hq => hc' q (List.mem_append_right _ hq))
        omega
      · have := turnLetters_carrier_range f tb o hlf x' k h' (fun q hq => hc' q (List.mem_append_left _ hq))
        have := turnLetters_carrier_range g _ _ hlg x k h (fun q hq => hc q (List.mem_append_right _ hq))
        omega
      · obtain ⟨p, e, tbE, h1, h2, h3⟩ := turnLetters_carrier_leaf g _ _ hlg x x' k h h'
          (fun q hq => hc q (List.mem_append_right _ hq)) (fun q hq => hc' q (List.mem_append_right _ hq))
        exact ⟨p, e, tbE, List.mem_append_right _ h1, h2, h3⟩
  | .cup q, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .cup q, tb, by simp [leavesFrom], h, h'⟩
  | .cap q, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .cap q, tb, by simp [leavesFrom], h, h'⟩
  | .table l s t, tb, o, _, x, x', k, h, h', _, _ => ⟨o, .table l s t, tb, by simp [leavesFrom], h, h'⟩
  | .occ _, _, _, _, _, _, _, h, _, _, _ | .read _, _, _, _, _, _, _, h, _, _, _
  | .select _, _, _, _, _, _, _, h, _, _, _ | .identity _, _, _, _, _, _, _, h, _, _, _ => by
      simp [turnLetters] at h

/-- **A leaf carrying each coordinate by one letter.** -/
def LeafTurnsInj (e : CExpr R₀.signature) : Prop :=
  ∀ (tb o : ℕ) (x x' : ℕ × ℕ) (k : ℕ), (x, k) ∈ turnLetters X ws letterCup tabTurns e tb o →
    (x', k) ∈ turnLetters X ws letterCup tabTurns e tb o → x = x'

theorem turnLetters_cup_inj (q : ℕ × Bool) : LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup)
    (tabTurns := tabTurns) (.cup q) := by
  intro tb o x x' k h h'
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
  obtain ⟨i, -, rfl, hi⟩ := h
  obtain ⟨i', -, rfl, hi'⟩ := h'
  obtain rfl : i = i' := by omega
  rfl

theorem turnLetters_cap_inj (q : ℕ × Bool) : LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup)
    (tabTurns := tabTurns) (.cap q) := by
  intro tb o x x' k h h'
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h h'
  obtain ⟨i, -, rfl, hi⟩ := h
  obtain ⟨i', -, rfl, hi'⟩ := h'
  obtain rfl : i = i' := by omega
  rfl

/-- A table whose turn slots name their letters carries each coordinate by one letter. -/
theorem turnLetters_table_inj (l : ℕ) (s t : ℕ × Bool)
    (hinj : ∀ p p', p ∈ tabTurns l s t → p' ∈ tabTurns l s t → p.2 = p'.2 → p.1 = p'.1) :
    LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup) (tabTurns := tabTurns) (.table l s t) := by
  intro tb o x x' k h h'
  simp only [turnLetters, List.mem_map, Prod.mk.injEq] at h h'
  obtain ⟨p, hp, rfl, hk⟩ := h
  obtain ⟨p', hp', rfl, hk'⟩ := h'
  rw [hinj p p' hp hp' (by omega)]

/-- **The carrier of a turn coordinate at a leaf carrying each coordinate by one letter is unique**: a letter
carrying the coordinate at a leaf reading slots is that letter, when the letters of the leaves reading slots carry
coordinates among their turn slots. -/
theorem carrier_unique {c : CExpr R₀.signature}
    (hl : ∀ p e, (p, e) ∈ leavesFrom c 0 → LeafReads X ws letterCup e → LeafTurnsIn X ws letterCup tabTurns e)
    {x x' : ℕ × ℕ} {k : ℕ} (h : (x, k) ∈ turnLetters X ws letterCup tabTurns c 0 0)
    (h' : (x', k) ∈ turnLetters X ws letterCup tabTurns c 0 0) (hc : CarrierAt X ws letterCup c x)
    (hc' : CarrierAt X ws letterCup c x')
    (hinj : ∀ e, (x.1, e) ∈ leavesFrom c 0 → LeafTurnsInj (X := X) (ws := ws) (letterCup := letterCup)
      (tabTurns := tabTurns) e) : x' = x := by
  obtain ⟨p, e, tbE, he, h1, h2⟩ := turnLetters_carrier_leaf c 0 0 hl x x' k h h' hc hc'
  have hb := turnLetters_bounds_gen X ws letterCup tabTurns e tbE p x k h1
  have hx : x.1 = p := by
    have := leafCount_of_mem_leavesFrom c 0 he
    simp only at this
    omega
  exact (hinj e (hx ▸ he) tbE p x x' k h1 h2).symm

end Carriers

section LeafRanges

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {tabTurns : ℕ → ℕ × Bool → ℕ × Bool → List (ℕ × ℕ)}

/-- **The letters of a read cup carry coordinates among its turn slots.** -/
theorem leafTurnsIn_cup (q : ℕ × Bool) : LeafTurnsIn X ws letterCup tabTurns (.cup q) := by
  intro tb o x k h
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨i, hi, -, rfl⟩ := h
  rw [nTurns_cup]
  simp only [runTgt, lettersAt, List.length_append, List.length_reverse, List.length_map, List.length_range] at hi
  omega

/-- **The letters of a cap with as many turn slots as letters carry coordinates among its turn slots.** -/
theorem leafTurnsIn_cap_of {q : ℕ × Bool}
    (hn : nTurns X ws letterCup (.cap q) = (portWordAt ws q).length + (portWordAt ws q).length) :
    LeafTurnsIn X ws letterCup tabTurns (.cap q) := by
  intro tb o x k h
  simp only [turnLetters, List.mem_map, List.mem_range, Prod.mk.injEq] at h
  obtain ⟨i, hi, -, rfl⟩ := h
  rw [hn]
  simp only [runSrc, lettersAt, List.length_append, List.length_reverse, List.length_map, List.length_range] at hi
  omega

/-- **The letters of a cap of a word reading slots carry coordinates among its turn slots**, the caps of the expansion
unread exactly at the rail words. -/
theorem leafTurnsIn_cap_wordCapAt {laws : R₀.Laws}
    {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []} {rail : Letter → Bool}
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w))
    (hFcap : ∀ a, Forced R₀ laws (letterCap a)) (q : ℕ × Bool) (hr : LeafReads X ws letterCup (.cap q)) :
    LeafTurnsIn X ws letterCup tabTurns (.cap q) := by
  have h1 := hr q rfl
  rw [turnCoords_cap_wordCapAt (letterCup := letterCup) (ws := ws) hcapX hFcap q] at h1
  have hn := nTurns_cap_wordCapAt X ws letterCup hcapX hFcap q
  split_ifs at h1 hn with hw
  · exact absurd rfl h1
  · exact leafTurnsIn_cap_of hn

/-- **The letters of a table whose turn slots are among its slots carry coordinates among them.** -/
theorem leafTurnsIn_table_of {l : ℕ} {s t : ℕ × Bool}
    (h : ∀ p ∈ tabTurns l s t, p.2 < nTurns X ws letterCup (.table l s t)) :
    LeafTurnsIn X ws letterCup tabTurns (.table l s t) := by
  intro tb o x k hk
  simp only [turnLetters, List.mem_map, Prod.mk.injEq] at hk
  obtain ⟨p, hp, -, rfl⟩ := hk
  have := h p hp
  omega

end LeafRanges

end SymPlGH.Paper.Section14Record
