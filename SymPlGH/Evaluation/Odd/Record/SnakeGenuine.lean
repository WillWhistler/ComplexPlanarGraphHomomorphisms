module

public import SymPlGH.Evaluation.Odd.Record.Snake

/-!
# The snake identities of genuine cups and caps

Lemma 13.25 (the duality of a letter and its dual), Lemma 15.24.

A datum whose dual letters have the dimensions of the letters, and whose cup and cap of every letter
are the coordinate pairings `[y = x]` (the coordinates of the dual letter read through the equality
of dimensions), satisfies the snake identities (`RecordDatum.snake_of_genuine`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **Genuine cups and caps satisfy the snake identities.** -/
theorem snake_of_genuine (hdim : ∀ a, R.letterDim (R.dual a) = R.letterDim a)
    (hcup : ∀ a (x : Fin (R.letterDim a)) (y : Fin (R.letterDim (R.dual a))),
      R.cup a (x, (y, ())) () = if Fin.cast (hdim a) y = x then 1 else 0)
    (hcap : ∀ a (y : Fin (R.letterDim (R.dual a))) (x : Fin (R.letterDim a)),
      R.cap a () (y, (x, ())) = if Fin.cast (hdim a) y = x then 1 else 0) :
    R.Snake := by
  refine ⟨fun a x x' => ?_, fun a y y' => ?_⟩
  · simp only [hcup, hcap, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_eq_single (Fin.cast (hdim a).symm x)]
    · simp only [Fin.cast_cast, Fin.cast_eq_self, ↓reduceIte]
    · intro y hy
      have hne : ¬ Fin.cast (hdim a) y = x := fun h => hy (by rw [← h]; simp)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  · simp only [hcup, hcap, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single (Fin.cast (hdim a) y)]
    · simp only [↓reduceIte]
      by_cases h : y = y'
      · simp [h]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => h (Fin.cast_injective _ e).symm)),
          ite_eq_right_of_eq_false _ _ (eq_false h)]
    · intro x hx
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hx))]
      split_ifs <;> rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
