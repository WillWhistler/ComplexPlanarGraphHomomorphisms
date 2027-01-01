module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenDecoSel

/-!
# Moving a term commutes with its prefixes and suffixes

See Lemma 14.37. A term over the decorated word program is moved by a slot permutation `h` by
multiplying its accumulated
members by `h` on the left (`DecoSel.move`). The prefixes and suffixes of a term (`DecoSel.take`, `DecoSel.drop`)
descend one path of the program and multiply the accumulated members on the right by the decorations, so they
commute with the move, as terms (not only as selected words):

* `move_one`, `move_move`, `len_move`: the move is an action of the slot permutations and keeps the length;
* `refTake_move`, `refDrop_move`, `dupTake_move`, `dupDrop_move`: the moves of the descents of one node;
* `take_move`, `drop_move`: the moves of the prefixes and suffixes of a term.

The evaluator passes a word node the input term moved by its twist after cutting it at a tensor product
(`evalO`, `outO`); by these identities one pass over the compressed expression, moving and cutting each term once,
computes the same terms.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (DecoProgram DecoNode)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}

namespace DecoSel

variable (P : DecoProgram) (D : DecoReading R)

/-- The move by the unit is the identity. -/
theorem move_one : ∀ σ : DecoSel R R.Perms, move 1 σ = σ
  | lit s => by simp only [move, SelWord.move_one]
  | ref i g b => by simp only [move, one_mul]
  | cat x y => by simp only [move, move_one x, move_one y]
  | dupRef s i g b => by
      simp only [move, one_mul]
      rw [show moveSlot 1 s = s from Sigma.ext rfl (heq_of_eq (R.readerAct_one _ _))]

/-- Two moves are the move by the product. -/
theorem move_move (a b : R.Perms) : ∀ σ : DecoSel R R.Perms, move a (move b σ) = move (a * b) σ
  | lit s => by simp only [move, SelWord.move_mul]
  | ref i g fwd => by simp only [move, mul_assoc]
  | cat x y => by simp only [move, move_move a b x, move_move a b y]
  | dupRef s i g fwd => by
      simp only [move, mul_assoc]
      rw [show moveSlot a (moveSlot b s) = moveSlot (a * b) s from
        Sigma.ext rfl (heq_of_eq (R.readerAct_mul a b _ _).symm)]

/-- The move keeps the length. -/
theorem len_move (h : R.Perms) : ∀ σ : DecoSel R R.Perms, len P (move h σ) = len P σ
  | lit s => by
      simp only [move, len]
      induction s with
      | nil => rfl
      | cons x s ih =>
          change (SelWord.move h s).length + 1 = s.length + 1
          rw [ih]
  | ref _ _ _ => rfl
  | cat x y => by simp only [move, len, len_move h x, len_move h y]
  | dupRef _ _ _ _ => rfl

/-- **A prefix of a moved node is the moved prefix.** -/
theorem refTake_move (h : R.Perms) : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    refTake P D i (h * g) b n = move h (refTake P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  conv_lhs => rw [refTake]
  conv_rhs => rw [refTake]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte, move]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              by_cases hnl : n ≤ P.len l
              · simp only [hnl, ↓reduceIte]
                exact ih l hl g true n
              · simp only [hnl, ↓reduceIte, move]
                rw [ih r hr]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hnr : n ≤ P.len r
              · simp only [hnr, ↓reduceIte]
                exact ih r hr g false n
              · simp only [hnr, ↓reduceIte, move]
                rw [ih l hl]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl g b n
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr g b n
        · simp only [hl, hr, ↓reduceDIte, move]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj g (!b) n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | deco k j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [mul_assoc]
        exact ih j hj (g * D.decoVal k) b n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | empty => rfl
  | letter _ => rfl

/-- **A suffix of a moved node is the moved suffix.** -/
theorem refDrop_move (h : R.Perms) : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
    refDrop P D i (h * g) b n = move h (refDrop P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  conv_lhs => rw [refDrop]
  conv_rhs => rw [refDrop]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte, move]
  simp only [h0, ↓reduceIte]
  by_cases hle : P.len i ≤ n
  · simp only [hle, ↓reduceIte, move]
    rfl
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              by_cases hnl : P.len l ≤ n
              · simp only [hnl, ↓reduceIte]
                exact ih r hr g true (n - P.len l)
              · simp only [hnl, ↓reduceIte, move]
                rw [ih l hl]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hnr : P.len r ≤ n
              · simp only [hnr, ↓reduceIte]
                exact ih l hl g false (n - P.len r)
              · simp only [hnr, ↓reduceIte, move]
                rw [ih r hr]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl g b n
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr g b n
        · simp only [hl, hr, ↓reduceDIte, move]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj g (!b) n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | deco k j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [mul_assoc]
        exact ih j hj (g * D.decoVal k) b n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | empty => rfl
  | letter _ => rfl

/-- **A prefix of the moved duplications of a node is the moved prefix.** -/
theorem dupTake_move (h : R.Perms) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
      dupTake P D (moveSlot h s) i (h * g) b n = move h (dupTake P D s i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  conv_lhs => rw [dupTake]
  conv_rhs => rw [dupTake]
  by_cases hle : 2 * P.len i ≤ n
  · simp only [hle, ↓reduceIte, move]
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              by_cases hnr : n ≤ 2 * P.len r
              · simp only [hnr, ↓reduceIte]
                exact ih r hr g true n
              · simp only [hnr, ↓reduceIte, move]
                rw [ih l hl]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hnl : n ≤ 2 * P.len l
              · simp only [hnl, ↓reduceIte]
                exact ih l hl g false n
              · simp only [hnl, ↓reduceIte, move]
                rw [ih r hr]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl g b n
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr g b n
        · simp only [hl, hr, ↓reduceDIte, move]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj g (!b) n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | deco k j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [mul_assoc]
        exact ih j hj (g * D.decoVal k) b n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | letter _ =>
      by_cases h0 : n = 0
      · simp only [h0, ↓reduceIte, move]
        rfl
      · simp only [h0, ↓reduceIte, move]
        rfl
  | empty => rfl

/-- **A suffix of the moved duplications of a node is the moved suffix.** -/
theorem dupDrop_move (h : R.Perms) (s : Σ a : Fin R.letters, Fin (R.readerCount a)) :
    ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ),
      dupDrop P D (moveSlot h s) i (h * g) b n = move h (dupDrop P D s i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  conv_lhs => rw [dupDrop]
  conv_rhs => rw [dupDrop]
  by_cases h0 : n = 0
  · simp only [h0, ↓reduceIte, move]
  simp only [h0, ↓reduceIte]
  by_cases hle : 2 * P.len i ≤ n
  · simp only [hle, ↓reduceIte, move]
    rfl
  simp only [hle, ↓reduceIte]
  generalize P.node i = nd
  cases nd with
  | cat l r =>
      by_cases hl : l < i
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          cases b with
          | true =>
              simp only [↓reduceIte]
              by_cases hnr : 2 * P.len r ≤ n
              · simp only [hnr, ↓reduceIte]
                exact ih l hl g true (n - 2 * P.len r)
              · simp only [hnr, ↓reduceIte, move]
                rw [ih r hr]
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hnl : 2 * P.len l ≤ n
              · simp only [hnl, ↓reduceIte]
                exact ih r hr g false (n - 2 * P.len l)
              · simp only [hnl, ↓reduceIte, move]
                rw [ih l hl]
        · simp only [hl, hr, ↓reduceDIte]
          exact ih l hl g b n
      · by_cases hr : r < i
        · simp only [hl, hr, ↓reduceDIte]
          exact ih r hr g b n
        · simp only [hl, hr, ↓reduceDIte, move]
          rfl
  | dual j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj g (!b) n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | deco k j =>
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        rw [mul_assoc]
        exact ih j hj (g * D.decoVal k) b n
      · simp only [hj, ↓reduceDIte, move]
        rfl
  | letter _ => rfl
  | empty => rfl

/-- **The prefix of a moved term is the moved prefix.** -/
theorem take_move (h : R.Perms) : ∀ (σ : DecoSel R R.Perms) (n : ℕ),
    take P D n (move h σ) = move h (take P D n σ)
  | lit s, n => by simp only [move, take, SelWord.move_take]
  | ref i g b, n => refTake_move P D h i g b n
  | cat x y, n => by
      simp only [move, take, len_move P h x]
      split_ifs
      · exact take_move h x n
      · simp only [move, take_move h y]
  | dupRef s i g b, n => dupTake_move P D h s i g b n

/-- **The suffix of a moved term is the moved suffix.** -/
theorem drop_move (h : R.Perms) : ∀ (σ : DecoSel R R.Perms) (n : ℕ),
    drop P D n (move h σ) = move h (drop P D n σ)
  | lit s, n => by simp only [move, drop, SelWord.move_drop]
  | ref i g b, n => refDrop_move P D h i g b n
  | cat x y, n => by
      simp only [move, drop, len_move P h x]
      split_ifs
      · exact drop_move h y (n - len P x)
      · simp only [move, drop_move h x]
  | dupRef s i g b, n => dupDrop_move P D h s i g b n

end DecoSel

end SymPlGH.Evaluation.Odd.Record
