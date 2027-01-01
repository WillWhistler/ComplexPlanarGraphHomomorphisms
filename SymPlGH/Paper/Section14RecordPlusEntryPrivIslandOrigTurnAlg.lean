module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandOrigTree

/-!
# Corresponding framed origins with a relation of their turn slots (Section 14.10; proof of Lemma 14.23)

Two framed origins **correspond under a relation `Rt` of turn slots** (`OCorrR`) at two tuples of variables when the
first is the output of an occurrence and the second an unframed variable, or both are variables with one value, or
both are turn slots related by `Rt`, with one bijection. At `Rt` everywhere true it is the correspondence `OCorr`
(`oCorr_iff_oCorrR`); at the relation `TurnEq t t'` of turn slots of one value in two turn tuples, corresponding turn
origins have one value. The correspondence passes through the composites, the moves and the shifts, the relation
shifted with the turn slots (`OCorrR.shiftVT`); alike origins on the expanded side (`PSameR`) compose with it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section CorrR

variable {d : ℕ}

/-- **Two framed origins correspond under a relation of their turn slots.** -/
def OCorrR (y y' : List (Fin d)) (Rt : ℕ → ℕ → Prop) (o o' : FOrig) : Prop :=
  (o.1 = .occOut ∧ ∃ i', o' = (.var i', 1)) ∨ (∃ (i i' : ℕ) (v : Fin d), o.1 = .var i ∧ o'.1 = .var i' ∧
    y[i]? = some v ∧ y'[i']? = some v ∧ o'.2 = o.2) ∨
    ∃ (i i' : ℕ), o.1 = .turn i ∧ o'.1 = .turn i' ∧ Rt i i' ∧ o'.2 = o.2

/-- **Two turn slots of one value** in two turn tuples. -/
def TurnEq (t t' : List (Fin d)) (i i' : ℕ) : Prop := ∃ v, t[i]? = some v ∧ t'[i']? = some v

theorem oCorr_iff_oCorrR {y y' : List (Fin d)} {o o' : FOrig} :
    OCorr y y' o o' ↔ OCorrR y y' (fun _ _ => True) o o' := by
  unfold OCorr OCorrR
  constructor
  · rintro (h | h | ⟨i, i', h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, i', h1, h2, trivial, h3⟩)
  · rintro (h | h | ⟨i, i', h1, h2, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨i, i', h1, h2, h3⟩)

theorem OCorrR.mono {y y' : List (Fin d)} {Rt Rt' : ℕ → ℕ → Prop} (hR : ∀ i i', Rt i i' → Rt' i i') {o o' : FOrig}
    (h : OCorrR y y' Rt o o') : OCorrR y y' Rt' o o' := by
  rcases h with h | h | ⟨i, i', h1, h2, h3, h4⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨i, i', h1, h2, hR i i' h3, h4⟩)

/-- **Turn slots of one value correspond**, and so do origins corresponding under it with `OCorr`. -/
theorem OCorrR.oCorr {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o') :
    OCorr y y' o o' := oCorr_iff_oCorrR.mpr (h.mono fun _ _ _ => trivial)

/-- **The turn origins of corresponding origins under `TurnEq` have one value.** -/
theorem OCorrR.turn_val {y y' t t' : List (Fin d)} {o o' : FOrig} (h : OCorrR y y' (TurnEq t t') o o') {i : ℕ}
    (hi : o.1 = .turn i) : ∃ i', o'.1 = .turn i' ∧ o'.2 = o.2 ∧ t'[i']? = t[i]? := by
  rcases h with ⟨h, -⟩ | ⟨j, j', v, h1, -⟩ | ⟨j, j', h1, h2, ⟨v, hv, hv'⟩, h4⟩
  · rw [hi] at h; cases h
  · rw [hi] at h1; cases h1
  · rw [hi] at h1
    obtain rfl := PosSrc.turn.inj h1
    exact ⟨j', h2, h4, by rw [hv, hv']⟩

theorem OCorrR.through {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o')
    (A B : List FOrig) : OCorrR y y' Rt (FOrig.through A o) (FOrig.through B o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3, h4⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h4; subst h1 h2 h4
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, h3, rfl⟩)

theorem OCorrR.move {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o')
    (M M' : ℕ → Equiv.Perm ℕ) : OCorrR y y' Rt (FOrig.move M o) (FOrig.move M' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3, h4⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h4; subst h1 h2 h4
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, h3, rfl⟩)

theorem OCorrR.shiftInp {y y' : List (Fin d)} {Rt : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o')
    (n n' : ℕ) : OCorrR y y' Rt (FOrig.shiftInp n o) (FOrig.shiftInp n' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3, h4⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨i, i', v, rfl, rfl, h3, h4, rfl⟩)
  · simp only at h1 h2 h4; subst h1 h2 h4
    exact Or.inr (Or.inr ⟨i, i', rfl, rfl, h3, rfl⟩)

/-- **Shifted origins correspond** at tuples whose variables from the shifts are those of the tuples, under a
relation of turn slots containing the shifted relation. -/
theorem OCorrR.shiftVT {y y' z z' : List (Fin d)} {Rt Rt' : ℕ → ℕ → Prop} {o o' : FOrig} (h : OCorrR y y' Rt o o')
    (a tb a' tb' : ℕ)
    (hz : ∀ i v, y[i]? = some v → z[a + i]? = some v) (hz' : ∀ i v, y'[i]? = some v → z'[a' + i]? = some v)
    (hR : ∀ i i', Rt i i' → Rt' (tb + i) (tb' + i')) :
    OCorrR z z' Rt' (FOrig.shiftVT a tb o) (FOrig.shiftVT a' tb' o') := by
  obtain ⟨o, π⟩ := o
  obtain ⟨o', π'⟩ := o'
  rcases h with h | ⟨i, i', v, h1, h2, h3, h4, h5⟩ | ⟨i, i', h1, h2, h3, h4⟩
  · obtain ⟨h, i', h'⟩ := h
    simp only at h; subst h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact Or.inl ⟨rfl, _, rfl⟩
  · simp only at h1 h2 h5; subst h1 h2 h5
    exact Or.inr (Or.inl ⟨a + i, a' + i', v, rfl, rfl, hz i v h3, hz' i' v h4, rfl⟩)
  · simp only at h1 h2 h4; subst h1 h2 h4
    exact Or.inr (Or.inr ⟨tb + i, tb' + i', rfl, rfl, hR i i' h3, rfl⟩)

/-- **The turn relation of slices**: turn slots of one value in two slices are turn slots of one value in the
tuples, shifted by the offsets of the slices. -/
theorem turnEq_shift {t t' z z' : List (Fin d)} {tb tb' : ℕ} (hz : ∀ i v, t[i]? = some v → z[tb + i]? = some v)
    (hz' : ∀ i v, t'[i]? = some v → z'[tb' + i]? = some v) :
    ∀ i i', TurnEq t t' i i' → TurnEq z z' (tb + i) (tb' + i') :=
  fun i i' ⟨v, h1, h2⟩ => ⟨v, hz i v h1, hz' i' v h2⟩

theorem getElem?_slice_turn (t : List (Fin d)) (a n : ℕ) :
    ∀ i v, ((t.drop a).take n)[i]? = some v → t[a + i]? = some v :=
  fun i v h => getElem?_sub_shift t a n i v h

/-- **Two framed origins of the expanded side are alike** at two tuples, their turn slots related by `Rt`. -/
def PSameR (y y₂ : List (Fin d)) (Rt : ℕ → ℕ → Prop) (o o₂ : FOrig) : Prop :=
  (o.1 = .occOut ∧ o₂.1 = .occOut) ∨ (∃ (i i₂ : ℕ) (v : Fin d), o.1 = .var i ∧ o₂.1 = .var i₂ ∧ y[i]? = some v ∧
    y₂[i₂]? = some v ∧ o₂.2 = o.2) ∨ ∃ (i i₂ : ℕ), o.1 = .turn i ∧ o₂.1 = .turn i₂ ∧ Rt i i₂ ∧ o₂.2 = o.2

/-- **Correspondence passes to an alike origin**, the relations of turn slots composed. -/
theorem OCorrR.of_pSameR {y y₂ y' : List (Fin d)} {R₁ R₂ R : ℕ → ℕ → Prop}
    (hR : ∀ i i₂ i', R₁ i i₂ → R₂ i₂ i' → R i i') {o o₂ o' : FOrig} (h₁ : PSameR y y₂ R₁ o o₂)
    (h₂ : OCorrR y₂ y' R₂ o₂ o') : OCorrR y y' R o o' := by
  rcases h₁ with ⟨h, h2⟩ | ⟨i, i₂, v, h1, h2, h3, h4, h5⟩ | ⟨i, i₂, h1, h2, h3, h4⟩
  · rcases h₂ with ⟨-, g⟩ | ⟨j, i', w, g1, -⟩ | ⟨j, i', g1, -⟩
    · exact Or.inl ⟨h, g⟩
    · rw [h2] at g1; cases g1
    · rw [h2] at g1; cases g1
  · rcases h₂ with ⟨g, -⟩ | ⟨j, i', w, g1, g2, g3, g4, g5⟩ | ⟨j, i', g1, -⟩
    · rw [h2] at g; cases g
    · rw [h2] at g1
      obtain rfl := PosSrc.var.inj g1
      rw [h4] at g3
      obtain rfl := Option.some.inj g3
      exact Or.inr (Or.inl ⟨i, i', v, h1, g2, h3, g4, g5.trans h5⟩)
    · rw [h2] at g1; cases g1
  · rcases h₂ with ⟨g, -⟩ | ⟨j, i', w, g1, -⟩ | ⟨j, i', g1, g2, g3, g4⟩
    · rw [h2] at g; cases g
    · rw [h2] at g1; cases g1
    · rw [h2] at g1
      obtain rfl := PosSrc.turn.inj g1
      exact Or.inr (Or.inr ⟨i, i', h1, g2, hR i _ i' h3 g3, g4.trans h4⟩)

theorem turnEq_trans {t t₂ t' : List (Fin d)} :
    ∀ i i₂ i', TurnEq t t₂ i i₂ → TurnEq t₂ t' i₂ i' → TurnEq t t' i i' := by
  rintro i i₂ i' ⟨v, h1, h2⟩ ⟨w, h3, h4⟩
  rw [h2] at h3
  obtain rfl := Option.some.inj h3
  exact ⟨v, h1, h4⟩

/-- A framed origin is alike to itself with its variables and turn slots read in two tuples with one value there. -/
theorem PSameR.shift_self {y z z' t u u' : List (Fin d)} (o : FOrig) (ho : ∀ j, o.1 ≠ .inp j) (a tb a' tb' : ℕ)
    (hv : ∀ i, o.1 = .var i → ∃ v, y[i]? = some v) (ht : ∀ i, o.1 = .turn i → ∃ v, t[i]? = some v)
    (hz : ∀ i v, y[i]? = some v → z[a + i]? = some v) (hz' : ∀ i v, y[i]? = some v → z'[a' + i]? = some v)
    (hu : ∀ i v, t[i]? = some v → u[tb + i]? = some v) (hu' : ∀ i v, t[i]? = some v → u'[tb' + i]? = some v) :
    PSameR z z' (TurnEq u u') (FOrig.shiftVT a tb o) (FOrig.shiftVT a' tb' o) := by
  obtain ⟨o, π⟩ := o
  cases o with
  | inp j => exact absurd rfl (ho j)
  | occOut => exact Or.inl ⟨rfl, rfl⟩
  | var i =>
      obtain ⟨v, hv⟩ := hv i rfl
      exact Or.inr (Or.inl ⟨a + i, a' + i, v, rfl, rfl, hz i v hv, hz' i v hv, rfl⟩)
  | turn i =>
      obtain ⟨v, hv⟩ := ht i rfl
      exact Or.inr (Or.inr ⟨tb + i, tb' + i, rfl, rfl, ⟨v, hu i v hv, hu' i v hv⟩, rfl⟩)

/-- **Two framed origins read from one origin of an arm are alike**, at tuples whose variables and turn slots from the
shifts are those of the tuples of the arm. -/
theorem PSameR.of_fRes {o o₂ x : FOrig} {a tb a₂ tb₂ : ℕ} {z y y₂ s t t₂ : List (Fin d)} (h : FRes o x a tb)
    (h₂ : FRes o₂ x a₂ tb₂) (hv : ∀ i, x.1 = .var i → ∃ v, z[i]? = some v)
    (ht : ∀ i, x.1 = .turn i → ∃ v, s[i]? = some v)
    (hz : ∀ i v, z[i]? = some v → y[a + i]? = some v) (hz₂ : ∀ i v, z[i]? = some v → y₂[a₂ + i]? = some v)
    (hs : ∀ i v, s[i]? = some v → t[tb + i]? = some v) (hs₂ : ∀ i v, s[i]? = some v → t₂[tb₂ + i]? = some v) :
    PSameR y y₂ (TurnEq t t₂) o o₂ := by
  rcases h with ⟨hx, ho⟩ | ⟨hn, hne, rfl⟩
  · rcases h₂ with ⟨-, ho₂⟩ | ⟨hn, hne, -⟩
    · exact Or.inl ⟨ho, ho₂⟩
    · rcases hx with h | ⟨j, h⟩
      · exact absurd h hne
      · exact absurd h (hn j)
  · rcases h₂ with ⟨hx, -⟩ | ⟨-, -, rfl⟩
    · rcases hx with h | ⟨j, h⟩
      · exact absurd h hne
      · exact absurd h (hn j)
    · exact PSameR.shift_self x hn a tb a₂ tb₂ hv ht hz hz₂ hs hs₂

end CorrR

end SymPlGH.Paper.Section14Record
