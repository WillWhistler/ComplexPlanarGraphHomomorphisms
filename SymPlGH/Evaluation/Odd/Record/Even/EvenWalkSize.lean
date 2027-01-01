module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkLeaves

/-!
# The number of tokens of the terms of the walk

Lemma 14.37: the selected words
are kept as terms over the decorated program, so that the evaluation stays polynomial for exponential expanded words.
A cut of a term into its prefix and its suffix adds at most two pieces of a descent along the program, so the prefix
and the suffix together have at most `6 P.length + 2` tokens more than the term (`ntok_take_drop`); a move keeps the
tokens.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr DecoProgram DecoNode readsOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Cuts along the program -/

section Cuts

variable (P : DecoProgram) (D : DecoReading R)

/-- The number of tokens of a term. -/
abbrev ntok (σ : DecoSel R R.Perms) : ℕ := σ.tokens.length

/-- A literal has one token. -/
@[simp] theorem ntok_lit (s : SelWord R) : ntok (DecoSel.lit s : DecoSel R R.Perms) = 1 := rfl
/-- A reference has one token. -/
@[simp] theorem ntok_ref (i : ℕ) (g : R.Perms) (b : Bool) : ntok (DecoSel.ref i g b : DecoSel R R.Perms) = 1 := rfl
/-- A concatenation has the tokens of its parts and one more. -/
@[simp] theorem ntok_cat (x y : DecoSel R R.Perms) : ntok (DecoSel.cat x y) = ntok x + ntok y + 1 := by
  simp [ntok, DecoSel.tokens]
  omega

/-- Moving a decorated selection keeps its number of tokens. -/
theorem ntok_move (h : R.Perms) (σ : DecoSel R R.Perms) : ntok (DecoSel.move h σ) = ntok σ := by
  simp [ntok, tokens_move]

/-- **A prefix of a node is at most three tokens per level of the program.** -/
theorem ntok_refTake : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), ntok (DecoSel.refTake P D i g b n) ≤ 3 * i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro g b n
    rw [DecoSel.refTake]
    by_cases hn : P.len i ≤ n
    · simp only [hn, ↓reduceIte, ntok_ref]
      omega
    · simp only [hn, ↓reduceIte]
      rcases P.node i with _ | p | ⟨l, r⟩ | j | ⟨h', j⟩
      · simp
      · simp
      · by_cases hl : l < i
        · by_cases hr : r < i
          · cases b
            · by_cases h2 : n ≤ P.len r
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2]
                have := ih r hr g false n; omega
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2, ntok_cat, ntok_ref]
                have := ih l hl g false (n - P.len r); omega
            · by_cases h2 : n ≤ P.len l
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2]
                have := ih l hl g true n; omega
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2, ntok_cat, ntok_ref]
                have := ih r hr g true (n - P.len l); omega
          · simp only [hl, hr, ↓reduceDIte]
            have := ih l hl g b n; omega
        · by_cases hr : r < i
          · simp only [hl, hr, ↓reduceDIte]
            have := ih r hr g b n; omega
          · simp [hl, hr]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          have := ih j hj g (!b) n; omega
        · simp [hj]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          have := ih j hj (g * D.decoVal h') b n; omega
        · simp [hj]

/-- **A suffix of a node is at most three tokens per level of the program.** -/
theorem ntok_refDrop : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), ntok (DecoSel.refDrop P D i g b n) ≤ 3 * i + 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro g b n
    rw [DecoSel.refDrop]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, ntok_ref]
      omega
    by_cases hn : P.len i ≤ n
    · simp only [h0, hn, ↓reduceIte, ntok_lit]
      omega
    · simp only [h0, hn, ↓reduceIte]
      rcases P.node i with _ | p | ⟨l, r⟩ | j | ⟨h', j⟩
      · simp
      · simp
      · by_cases hl : l < i
        · by_cases hr : r < i
          · cases b
            · by_cases h2 : P.len r ≤ n
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2]
                have := ih l hl g false (n - P.len r); omega
              · simp only [hl, hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, h2, ntok_cat, ntok_ref]
                have := ih r hr g false n; omega
            · by_cases h2 : P.len l ≤ n
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2]
                have := ih r hr g true (n - P.len l); omega
              · simp only [hl, hr, ↓reduceDIte, ↓reduceIte, h2, ntok_cat, ntok_ref]
                have := ih l hl g true n; omega
          · simp only [hl, hr, ↓reduceDIte]
            have := ih l hl g b n; omega
        · by_cases hr : r < i
          · simp only [hl, hr, ↓reduceDIte]
            have := ih r hr g b n; omega
          · simp [hl, hr]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          have := ih j hj g (!b) n; omega
        · simp [hj]
      · by_cases hj : j < i
        · simp only [hj, ↓reduceDIte]
          have := ih j hj (g * D.decoVal h') b n; omega
        · simp [hj]

/-- The prefix of a reference has at most `3 * P.length + 1` tokens. -/
theorem ntok_refTake_le (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) :
    ntok (DecoSel.refTake P D i g b n) ≤ 3 * P.length + 1 := by
  by_cases hi : i < P.length
  · have := ntok_refTake P D i g b n; omega
  · have hl : P.len i = 0 := SymPlGH.Record.Direct.CompileProg.len_of_length_le (by omega)
    rw [DecoSel.refTake]
    simp only [show P.len i ≤ n by omega, ↓reduceIte, ntok_ref]
    omega

/-- The suffix of a reference has at most `3 * P.length + 1` tokens. -/
theorem ntok_refDrop_le (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ) :
    ntok (DecoSel.refDrop P D i g b n) ≤ 3 * P.length + 1 := by
  by_cases hi : i < P.length
  · have := ntok_refDrop P D i g b n; omega
  · have hl : P.len i = 0 := SymPlGH.Record.Direct.CompileProg.len_of_length_le (by omega)
    rw [DecoSel.refDrop]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte, ntok_ref]
      omega
    · simp only [h0, show P.len i ≤ n by omega, ↓reduceIte, ntok_lit]
      omega

/-- A prefix at least as long as the term has at most its tokens. -/
theorem ntok_take_full : ∀ (σ : DecoSel R R.Perms) (n : ℕ), DecoSel.len P σ ≤ n →
    ntok (DecoSel.take P D n σ) ≤ ntok σ
  | .lit _, _, _ => by simp [DecoSel.take]
  | .ref i g b, n, h => by
      have : P.len i ≤ n := h
      simp only [DecoSel.take]
      rw [DecoSel.refTake]
      simp [this]
  | .cat x y, n, h => by
      simp only [DecoSel.len] at h
      simp only [DecoSel.take]
      split_ifs with h1
      · have := ntok_take_full x n (by omega); simp only [ntok_cat]; omega
      · have := ntok_take_full y (n - DecoSel.len P x) (by omega); simp only [ntok_cat]; omega
  | .dupRef s i g b, n, h => by
      simp only [DecoSel.take]
      rw [DecoSel.dupTake]
      have : 2 * P.len i ≤ n := by simpa [DecoSel.len] using h
      simp [this]

/-- The suffix after no letter has at most the tokens of the term. -/
theorem ntok_drop_zero : ∀ σ : DecoSel R R.Perms, ntok (DecoSel.drop P D 0 σ) ≤ ntok σ
  | .lit _ => by simp [DecoSel.drop]
  | .ref i g b => by
      simp only [DecoSel.drop]
      rw [DecoSel.refDrop]
      simp
  | .cat x y => by
      simp only [DecoSel.drop]
      split_ifs with h1
      · have := ntok_drop_zero y; simp only [ntok_cat, Nat.zero_sub] at *; omega
      · have := ntok_drop_zero x; simp only [ntok_cat]; omega
  | .dupRef s i g b => by
      simp only [DecoSel.drop]
      rw [DecoSel.dupDrop]
      simp

/-- **The prefix and the suffix of a term together have at most `6 P.length + 2` tokens more than the term.** -/
theorem ntok_take_drop (n : ℕ) : ∀ σ : DecoSel R R.Perms, NoDupRef σ →
    ntok (DecoSel.take P D n σ) + ntok (DecoSel.drop P D n σ) ≤ ntok σ + 6 * P.length + 2
  | .lit _, _ => by simp [DecoSel.take, DecoSel.drop]
  | .ref i g b, _ => by
      have h1 := ntok_refTake_le P D i g b n
      have h2 := ntok_refDrop_le P D i g b n
      simp only [DecoSel.take, DecoSel.drop, ntok_ref]
      omega
  | .cat x y, hxy => by
      obtain ⟨hx, hy⟩ := hxy
      simp only [DecoSel.take, DecoSel.drop]
      split_ifs with h1 h2 h2
      · have e1 := ntok_take_full P D x n h2
        have e2 : n - DecoSel.len P x = 0 := by omega
        have e3 := ntok_drop_zero P D y
        rw [e2]
        simp only [ntok_cat]
        omega
      · have := ntok_take_drop n x hx
        simp only [ntok_cat]
        omega
      · have := ntok_take_drop (n - DecoSel.len P x) y hy
        simp only [ntok_cat]
        omega
      · omega
  | .dupRef _ _ _ _, h => h.elim

/-- The prefix of a selection without duplicated references has at most `6 * P.length + 1` more tokens than the
selection. -/
theorem ntok_take (n : ℕ) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    ntok (DecoSel.take P D n σ) ≤ ntok σ + 6 * P.length + 1 := by
  have := ntok_take_drop P D n σ hσ
  have : 1 ≤ ntok (DecoSel.drop P D n σ) := List.length_pos_of_ne_nil (tokens_ne_nil _)
  omega

/-- The suffix of a selection without duplicated references has at most `6 * P.length + 1` more tokens than the
selection. -/
theorem ntok_drop (n : ℕ) (σ : DecoSel R R.Perms) (hσ : NoDupRef σ) :
    ntok (DecoSel.drop P D n σ) ≤ ntok σ + 6 * P.length + 1 := by
  have := ntok_take_drop P D n σ hσ
  have : 1 ≤ ntok (DecoSel.take P D n σ) := List.length_pos_of_ne_nil (tokens_ne_nil _)
  omega

end Cuts

end SymPlGH.Evaluation.Odd.Record.EvenProg
