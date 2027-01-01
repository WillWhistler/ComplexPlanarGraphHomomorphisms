module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSize

/-!
# The tokens of the terms of the walk

Lemma 14.37: the terms of the
walk stay small token by token. A term has small tokens (`SmallToks LW JB`) when its explicit words have at most `LW`
letters and its nodes are at most `JB`. Cuts keep small tokens, since a cut of an explicit word is shorter and a cut of
a node reads nodes below it (`smallToks_take`, `smallToks_drop`); so do moves and concatenations. A small token is encoded in
at most `tokB LW JB` bits (`tokBits_size_le`), so a term with small tokens is encoded in at most
`2 (n (tokB LW JB + 1) + 1)` bits for `n` tokens (`termBits_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Tok

variable (P : DecoProgram) (D : DecoReading R)

/-- **The tokens of a term are small**: its explicit words have at most `LW` letters and its nodes are at most
`JB`. -/
def SmallToks (LW JB : ℕ) (σ : DecoSel R R.Perms) : Prop :=
  ∀ t ∈ σ.tokens, t.2.1.length ≤ LW ∧ t.2.2.1 ≤ JB

variable {LW JB : ℕ}

/-- A literal has small tokens exactly when its word has length at most `LW`. -/
@[simp] theorem smallToks_lit (s : SelWord R) : SmallToks LW JB (DecoSel.lit s : DecoSel R R.Perms) ↔ s.length ≤ LW := by
  simp [SmallToks, DecoSel.tokens]

/-- A reference has small tokens exactly when its node is at most `JB`. -/
@[simp] theorem smallToks_ref (i : ℕ) (g : R.Perms) (b : Bool) :
    SmallToks LW JB (DecoSel.ref i g b : DecoSel R R.Perms) ↔ i ≤ JB := by
  simp [SmallToks, DecoSel.tokens]

/-- A concatenation has small tokens exactly when both parts do. -/
@[simp] theorem smallToks_cat (x y : DecoSel R R.Perms) :
    SmallToks LW JB (DecoSel.cat x y) ↔ SmallToks LW JB x ∧ SmallToks LW JB y := by
  simp only [SmallToks, DecoSel.tokens, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun t ht => h t (Or.inl (Or.inl ht)), fun t ht => h t (Or.inl (Or.inr ht))⟩
  · rintro ⟨hx, hy⟩ t ((ht | ht) | rfl)
    · exact hx t ht
    · exact hy t ht
    · simp

/-- Moving a token keeps the length of its word and its node. -/
theorem moveTok_fields (h : R.Perms) (t : Tok R) :
    (moveTok h t).2.1.length = t.2.1.length ∧ (moveTok h t).2.2.1 = t.2.2.1 := by
  refine ⟨?_, rfl⟩
  simp only [moveTok]
  split_ifs
  · have e := congrArg List.length (SelWord.letters_move h t.2.1)
    simpa [SelWord.letters] using e
  · rfl

/-- Moving a decorated selection keeps its tokens small. -/
@[simp] theorem smallToks_move (h : R.Perms) (σ : DecoSel R R.Perms) :
    SmallToks LW JB (DecoSel.move h σ) ↔ SmallToks LW JB σ := by
  simp only [SmallToks, tokens_move, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    (moveTok_fields h _).1, (moveTok_fields h _).2]

/-- **A prefix of a node at most `JB` has small tokens.** -/
theorem smallToks_refTake : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), i ≤ JB →
    SmallToks LW JB (DecoSel.refTake P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro g b n hi
    rw [DecoSel.refTake]
    by_cases hn : P.len i ≤ n
    · simp only [hn, ↓reduceIte, smallToks_ref]
      exact hi
    · simp only [hn, ↓reduceIte]
      rcases P.node i with _ | p | ⟨l, r⟩ | j | ⟨h', j⟩
      · simp
      · simp
      · by_cases hl : l < i
        · by_cases hr : r < i
          · cases b
            · by_cases h2 : n ≤ P.len r
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2]
                exact ih r hr g false n (by omega)
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2, smallToks_cat, smallToks_ref]
                exact ⟨by omega, ih l hl g false (n - P.len r) (by omega)⟩
            · by_cases h2 : n ≤ P.len l
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2]
                exact ih l hl g true n (by omega)
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2, smallToks_cat, smallToks_ref]
                exact ⟨by omega, ih r hr g true (n - P.len l) (by omega)⟩
          · simp only [hl, hr, ↓reduceDIte]
            exact ih l hl g b n (by omega)
        · by_cases hr : r < i
          · simp only [hl, hr, ↓reduceDIte]
            exact ih r hr g b n (by omega)
          · simp [hl, hr]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          exact ih j hj g (!b) n (by omega)
        · simp [hj]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          exact ih j hj (g * D.decoVal h') b n (by omega)
        · simp [hj]

/-- **A suffix of a node at most `JB` has small tokens.** -/
theorem smallToks_refDrop : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), i ≤ JB →
    SmallToks LW JB (DecoSel.refDrop P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro g b n hi
    rw [DecoSel.refDrop]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, smallToks_ref]
      exact hi
    by_cases hn : P.len i ≤ n
    · simp only [h0, hn, ↓reduceIte, smallToks_lit]
      simp
    · simp only [h0, hn, ↓reduceIte]
      rcases P.node i with _ | p | ⟨l, r⟩ | j | ⟨h', j⟩
      · simp
      · simp
      · by_cases hl : l < i
        · by_cases hr : r < i
          · cases b
            · by_cases h2 : P.len r ≤ n
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2]
                exact ih l hl g false (n - P.len r) (by omega)
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2, smallToks_cat, smallToks_ref]
                exact ⟨ih r hr g false n (by omega), by omega⟩
            · by_cases h2 : P.len l ≤ n
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2]
                exact ih r hr g true (n - P.len l) (by omega)
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2, smallToks_cat, smallToks_ref]
                exact ⟨ih l hl g true n (by omega), by omega⟩
          · simp only [hl, hr, ↓reduceDIte]
            exact ih l hl g b n (by omega)
        · by_cases hr : r < i
          · simp only [hl, hr, ↓reduceDIte]
            exact ih r hr g b n (by omega)
          · simp [hl, hr]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          exact ih j hj g (!b) n (by omega)
        · simp [hj]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          exact ih j hj (g * D.decoVal h') b n (by omega)
        · simp [hj]

/-- **A prefix of a term with small tokens has small tokens.** -/
theorem smallToks_take (n : ℕ) : ∀ σ : DecoSel R R.Perms, NoDupRef σ → SmallToks LW JB σ →
    SmallToks LW JB (DecoSel.take P D n σ)
  | .lit s, _, h => by
      simp only [DecoSel.take, smallToks_lit] at h ⊢
      simp only [List.length_take]
      omega
  | .ref i g b, _, h => by
      simp only [DecoSel.take]
      exact smallToks_refTake P D i g b n ((smallToks_ref i g b).mp h)
  | .cat x y, hxy, h => by
      rw [smallToks_cat] at h
      simp only [DecoSel.take]
      split_ifs
      · exact smallToks_take n x hxy.1 h.1
      · rw [smallToks_cat]
        exact ⟨h.1, smallToks_take _ y hxy.2 h.2⟩
  | .dupRef _ _ _ _, hd, _ => hd.elim

/-- **A suffix of a term with small tokens has small tokens.** -/
theorem smallToks_drop (n : ℕ) : ∀ σ : DecoSel R R.Perms, NoDupRef σ → SmallToks LW JB σ →
    SmallToks LW JB (DecoSel.drop P D n σ)
  | .lit s, _, h => by
      simp only [DecoSel.drop, smallToks_lit] at h ⊢
      simp only [List.length_drop]
      omega
  | .ref i g b, _, h => by
      simp only [DecoSel.drop]
      exact smallToks_refDrop P D i g b n ((smallToks_ref i g b).mp h)
  | .cat x y, hxy, h => by
      rw [smallToks_cat] at h
      simp only [DecoSel.drop]
      split_ifs
      · exact smallToks_drop _ y hxy.2 h.2
      · rw [smallToks_cat]
        exact ⟨smallToks_drop n x hxy.1 h.1, h.2⟩
  | .dupRef _ _ _ _, hd, _ => hd.elim

/-- Small tokens stay small at larger bounds. -/
theorem SmallToks.mono {LW' JB' : ℕ} {σ : DecoSel R R.Perms} (h : SmallToks LW JB σ) (hL : LW ≤ LW') (hJ : JB ≤ JB') :
    SmallToks LW' JB' σ := fun t ht => ⟨(h t ht).1.trans hL, (h t ht).2.trans hJ⟩

end Tok

/-! ## The sizes of small tokens -/

section Sizes

variable (R) in
/-- The largest size of a selected letter. -/
def slotSize : ℕ := ∑ s : (Σ a : Fin R.letters, Fin (R.readerCount a)), (slotBits (R := R)).size s

/-- Every slot has encoding size at most `slotSize R`. -/
theorem slotBits_size_le (s : Σ a : Fin R.letters, Fin (R.readerCount a)) : (slotBits (R := R)).size s ≤ slotSize R :=
  finiteTypeBitEncoding_size_le_uniform _ s

/-- The tags of the tokens of a term are at most three. -/
theorem tag_le_of_mem : ∀ (σ : DecoSel R R.Perms) (t : Tok R), t ∈ σ.tokens → t.1 ≤ 3
  | .lit _, t, ht => by
      simp only [DecoSel.tokens, List.mem_singleton] at ht
      subst ht
      simp
  | .ref _ _ _, t, ht => by
      simp only [DecoSel.tokens, List.mem_singleton] at ht
      subst ht
      simp
  | .cat x y, t, ht => by
      simp only [DecoSel.tokens, List.mem_append, List.mem_singleton] at ht
      rcases ht with (ht | ht) | rfl
      · exact tag_le_of_mem x t ht
      · exact tag_le_of_mem y t ht
      · simp
  | .dupRef _ _ _ _, t, ht => by
      simp only [DecoSel.tokens, List.mem_singleton] at ht
      subst ht
      simp

variable (R) in
/-- **A bound of the size of a small token.** -/
def tokB (LW JB : ℕ) : ℕ :=
  2 * 2 + 1 + (2 * (2 * (LW * (slotSize R + 1) + 1)) + 1 + (2 * Nat.size JB + 1 + (2 * permsSize R + 1 + 1)))

/-- **A small token is encoded in at most `tokB LW JB` bits.** -/
theorem tokBits_size_le {LW JB : ℕ} {t : Tok R} (h1 : t.1 ≤ 3) (h2 : t.2.1.length ≤ LW) (h3 : t.2.2.1 ≤ JB) :
    (tokBits R).size t ≤ tokB R LW JB := by
  obtain ⟨a, s, i, g, b⟩ := t
  dsimp only at h1 h2 h3
  have ha : Nat.size a ≤ 2 := Nat.size_le.mpr (by omega)
  have hs : (selWordBits (R := R)).size s ≤ 2 * (s.length * (slotSize R + 1) + 1) :=
    listBitEncoding_size_le _ _ _ fun x _ => slotBits_size_le x
  have hs' : s.length * (slotSize R + 1) ≤ LW * (slotSize R + 1) := Nat.mul_le_mul_right _ h2
  have hi : Nat.size i ≤ Nat.size JB := Nat.size_le_size h3
  have hg := permsBits_size_le (R := R) g
  simp only [tokBits, decoTokBits, prodBitEncoding_size, natBitEncoding_size_eq_natSize, boolBitEncoding_size,
    tokB]
  omega

/-- **A term with small tokens is encoded in at most `2 (n (tokB LW JB + 1) + 1)` bits** for `n` tokens. -/
theorem termBits_size_le {LW JB : ℕ} (σ : DecoSel R R.Perms) (h : SmallToks LW JB σ) :
    (termBits R).size σ.tokens ≤ 2 * (ntok σ * (tokB R LW JB + 1) + 1) :=
  listBitEncoding_size_le _ _ _ fun t ht => tokBits_size_le (tag_le_of_mem σ t ht) (h t ht).1 (h t ht).2

end Sizes

end SymPlGH.Evaluation.Odd.Record.EvenProg
