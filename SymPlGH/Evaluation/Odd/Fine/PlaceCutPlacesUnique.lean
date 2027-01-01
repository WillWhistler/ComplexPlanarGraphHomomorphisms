module

public import Mathlib

/-!
# The places of a nonzero product of place cuts are unique (Lemma 15.17)

Lemma 15.17.

For orthogonal families of idempotents `P_i`, `Q_j` commuting with each other, a nonzero product `P_i Q_j Z` determines
`i` and `j`: if `P_i Q_j Z = P_(i') Q_(j') Z'` is nonzero then `i = i'` and `j = j'` (`Fine.placeCut_places_unique`).
So the place pair of the cut of a live piece, the vacuum of the piece, does not depend on the decomposition chosen.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

/-- **The places of a nonzero product of place cuts are unique.** -/
theorem placeCut_places_unique {ι IL IR : Type} [Fintype ι] [DecidableEq ι] [DecidableEq IL] [DecidableEq IR]
    (P : IL → Matrix ι ι ℂ) (Q : IR → Matrix ι ι ℂ)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0)
    (hPQ : ∀ i j, P i * Q j = Q j * P i) {i i' : IL} {j j' : IR} {Z Z' : Matrix ι ι ℂ}
    (he : P i * Q j * Z = P i' * Q j' * Z') (hne : P i * Q j * Z ≠ 0) : i = i' ∧ j = j' := by
  have hPP : P i * P i = P i := by rw [hP]; simp
  have hQQ : Q j * Q j = Q j := by rw [hQ]; simp
  constructor
  · by_contra hi
    apply hne
    calc P i * Q j * Z = P i * (P i * Q j * Z) := by simp only [← Matrix.mul_assoc, hPP]
      _ = P i * (P i' * Q j' * Z') := by rw [he]
      _ = 0 := by simp only [← Matrix.mul_assoc]; rw [hP, ite_eq_right hi]; simp
  · by_contra hj
    apply hne
    calc P i * Q j * Z = Q j * (P i * Q j * Z) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc (P i) (Q j) (Q j), hQQ]
      _ = Q j * (P i' * Q j' * Z') := by rw [he]
      _ = 0 := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hPQ, Matrix.mul_assoc (P i'), hQ, ite_eq_right hj]; simp

end SymPlGH.Evaluation.Odd.Fine
