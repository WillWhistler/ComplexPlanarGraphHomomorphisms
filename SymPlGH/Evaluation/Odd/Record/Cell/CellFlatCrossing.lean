module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFlatSectionsOn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetterMats

/-!
# Flat half-passages from a reading in crossing form (Lemmas 15.16 and 15.17)

Lemma 15.16 (the masked passage is natural for the passages of the old reference),
Lemma 15.16 (every chain passes every realized probe and every total-zero range on it, naturally
for its structure), Lemma 15.17 (the half-passage of an opened word through a letter: the reading of
the passage of its realization, followed by the passage of the points past the letter).

The reading `R` of the passage of a realized word through a letter is block diagonal in the pins (it is left linear
for the points). It is **in crossing form on a pin-wise range** `E t` (`CrossingFormOn`) when, on the range at the pin
`t`, it splits the letter by the blocks `PW u t` of the passage of the pins past the letter and transports the word by
`τ′ u t` on the block of the target pin `u`: the reading of the crossing of the letter with the realization word,
the letter passed literally inside each block. Then the half-passage `letterMat c R`, the reading followed by the
passage `c` of the pins past the letter, has the block `PW t′ t ⊗ τ′ t′ t` on the range
(`letterMat_block_of_crossingFormOn`), by the column orthogonality of the blocks of `c`; with the covariance of the
ranges and the composition of the transports it is flat on the range (`flatOn_letterMat_of_crossingFormOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Finset SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine

section CrossingForm

variable {Y Tp W : Type} [Fintype Y] [DecidableEq Y] [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W]

/-- **The reading of a passage through a letter in crossing form on a pin-wise range**: block diagonal in the pins,
and on the range at the pin `t` the sum over the target pins `u` of the block `PW u t` of the passage of the pins past
the letter on the letter, times the transport `τ′ u t` on the word. -/
def CrossingFormOn (c : Matrix (Y × Tp) (Tp × Y) ℂ) (R : Matrix (Tp × (Y × W)) (Tp × (W × Y)) ℂ)
    (E : Tp → Matrix W W ℂ) (τ' : Tp → Tp → Matrix W W ℂ) : Prop :=
  ∀ s y₁ w' t w y', ∑ w'', R (s, (y₁, w')) (t, (w'', y')) * E t w'' w =
    if s = t then ∑ u, passageBlock c u t y₁ y' * (τ' u t * E t) w' w else 0

/-- **Crossing form passes to a covariant subrange**: if the reading is in crossing form on `F` and `E t` lies in
`F t`, it is in crossing form on `E` with the same transports. -/
theorem CrossingFormOn.mono {c : Matrix (Y × Tp) (Tp × Y) ℂ} {R : Matrix (Tp × (Y × W)) (Tp × (W × Y)) ℂ}
    {F E : Tp → Matrix W W ℂ} {τ' : Tp → Tp → Matrix W W ℂ} (hR : CrossingFormOn c R F τ')
    (hEF : ∀ t, F t * E t = E t) : CrossingFormOn c R E τ' := by
  intro s y₁ w' t w y'
  have hE : ∀ w'', E t w'' w = ∑ v, F t w'' v * E t v w := fun w'' => by
    have h := congrFun (congrFun (hEF t) w'') w
    rw [Matrix.mul_apply] at h
    exact h.symm
  calc ∑ w'', R (s, (y₁, w')) (t, (w'', y')) * E t w'' w
      = ∑ v, (∑ w'', R (s, (y₁, w')) (t, (w'', y')) * F t w'' v) * E t v w := by
        rw [Finset.sum_congr rfl fun w'' _ => congrArg (R (s, (y₁, w')) (t, (w'', y')) * ·) (hE w'')]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w'' _ => by ring
    _ = if s = t then ∑ u, passageBlock c u t y₁ y' * (τ' u t * E t) w' w else 0 := by
        simp only [hR s y₁ w' t]
        split_ifs
        · simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          have e : (τ' u t * E t) w' w = ∑ v, (τ' u t * F t) w' v * E t v w := by
            rw [← Matrix.mul_apply, Matrix.mul_assoc, hEF t]
          rw [e, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
        · simp

end CrossingForm

end SymPlGH.Evaluation.Odd.Record
