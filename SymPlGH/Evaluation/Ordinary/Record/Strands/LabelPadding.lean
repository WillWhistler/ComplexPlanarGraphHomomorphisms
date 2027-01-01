module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelFrames

/-!
# Padded coordinates in the labelled evaluation

See Lemma 17.27. The coordinates of every letter may be embedded into a larger set of
coordinates (`emb`). A family of blocks extended by zero off the embedded coordinates (`padBlk`) is intertwined with
the family by the frames of the embedding (`padBlk_frame`), so a closed expression has the same labelled evaluation
over the two families at every exterior label (`lvalB_padBlk_closed`), and a state has its padded coordinates at the
embedded tuples and zero elsewhere (`lvalB_padBlk_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record
open Matrix
open scoped Matrix BigOperators

variable {n : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {A : Type} {inp out : A → List (Fin n)}
  {K : Type} [CommRing K] {dA dB : Fin n → ℕ} (emb : ∀ x, Fin (dA x) → Fin (dB x))

/-- The embedding of the coordinates of a word, letter by letter. -/
def padWordEmb : ∀ w : List (Fin n), WordIdx dA w → WordIdx dB w
  | [], _ => ()
  | x :: w, i => (emb x i.1, padWordEmb w i.2)

/-- The padded embedding of a word is injective when the letter embeddings are. -/
theorem padWordEmb_injective (hemb : ∀ x, Function.Injective (emb x)) :
    ∀ w : List (Fin n), Function.Injective (padWordEmb emb w)
  | [], _, _, _ => rfl
  | x :: w, i, i', h => by
    simp only [padWordEmb, Prod.mk.injEq] at h
    exact Prod.ext (hemb x h.1) (padWordEmb_injective hemb w h.2)

/-- **The frame of an embedding of coordinates**: the entry `1` at an embedded coordinate. -/
def embFrame (x : Fin n) (_ _ : Λ) : Matrix (Fin (dB x)) (Fin (dA x)) K :=
  fun j i => if j = emb x i then 1 else 0

/-- The word frame of embedded frames. -/
theorem wordFrame_embFrame : ∀ (w : List (Fin n)) (p : Path Λ w) (j : WordIdx dB w) (i : WordIdx dA w),
    wordFrame (embFrame (K := K) (Λ := Λ) emb) w p j i = if j = padWordEmb emb w i then 1 else 0
  | [], _, _, _ => by simp [wordFrame]
  | x :: w, p, j, i => by
    simp only [wordFrame, embFrame, wordFrame_embFrame w, padWordEmb, Prod.ext_iff]
    split_ifs <;> simp_all

/-- **The blocks extended by zero** off the embedded coordinates. -/
def padBlk (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    (a : A) (p : Path Λ (inp a)) (q : Path Λ (out a)) : Matrix (WordIdx dB (out a)) (WordIdx dB (inp a)) K :=
  fun j i => ∑ j₀, ∑ i₀, (if j = padWordEmb emb (out a) j₀ then 1 else 0) *
    (if i = padWordEmb emb (inp a) i₀ then 1 else 0) * blk a p q j₀ i₀

variable (hemb : ∀ x, Function.Injective (emb x))

include hemb in
/-- Padding blocks along embeddings. -/
theorem padBlk_emb (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    (a : A) (p : Path Λ (inp a)) (q : Path Λ (out a)) (j : WordIdx dB (out a)) (i₀ : WordIdx dA (inp a)) :
    padBlk emb blk a p q j (padWordEmb emb (inp a) i₀) =
      ∑ j₀, (if j = padWordEmb emb (out a) j₀ then 1 else 0) * blk a p q j₀ i₀ := by
  simp only [padBlk]
  refine Finset.sum_congr rfl fun j₀ _ => ?_
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro i₁ _ h
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun e => h (padWordEmb_injective emb hemb _ e).symm), mul_zero, zero_mul]
  · simp

include hemb in
/-- **The frames of the embedding intertwine the padded blocks with the blocks.** -/
theorem padBlk_frame
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    (a : A) (p : Path Λ (inp a)) (q : Path Λ (out a)) :
    padBlk emb blk a p q * wordFrame (embFrame emb) (inp a) p = wordFrame (embFrame emb) (out a) q * blk a p q := by
  ext j i
  simp only [Matrix.mul_apply, wordFrame_embFrame]
  rw [Finset.sum_eq_single (padWordEmb emb (inp a) i)]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one, padBlk_emb emb hemb]
  · intro i' _ h
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]
  · simp

include hemb in
/-- **A closed expression has the same labelled evaluation over the padded blocks** at every exterior label. -/
theorem lvalB_padBlk_closed
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    (e : PExpr A inp out [] []) (x : Λ) :
    lvalB (padBlk emb blk) e (atLabel x, ()) (atLabel x, ()) = lvalB blk e (atLabel x, ()) (atLabel x, ()) :=
  lvalB_frame_closed (embFrame emb) (fun a p q _ _ => padBlk_frame emb hemb blk a p q) e x

include hemb in
/-- **A state over the padded blocks** is the state over the blocks at the embedded tuples and zero elsewhere. -/
theorem lvalB_padBlk_state
    (blk : ∀ a, Path Λ (inp a) → Path Λ (out a) → Matrix (WordIdx dA (out a)) (WordIdx dA (inp a)) K)
    {w : List (Fin n)} (e : PExpr A inp out [] w) (x : Λ) (q : Path Λ w) (j : WordIdx dB w) :
    lvalB (padBlk emb blk) e (q, j) (atLabel x, ()) =
      ∑ j₀, (if j = padWordEmb emb w j₀ then 1 else 0) * lvalB blk e (q, j₀) (atLabel x, ()) := by
  have h := lvalB_frame (embFrame (K := K) emb) (fun a p q _ _ => padBlk_frame emb hemb blk a p q) e (atLabel x) q
    j ()
  simp only [wordFrame, Fintype.sum_unique, Matrix.one_apply_eq, mul_one, wordFrame_embFrame] at h
  exact h

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
