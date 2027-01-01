module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapes

/-!
# A range of the codes of the values of all shapes

Section 12 and Lemma 14.36. The shapes of the readings of the nested
fold are finitely many, so one range holds the codes of the values of every shape (`shapeCount_le_shapeCap`); it is
taken above a given bound `m` as well (`lt_shapeCap`), so it is positive; every range above it has the same
bounds (`shapeCount_le_of_shapeCap_le`, `lt_of_shapeCap_le`, `pos_of_shapeCap_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} (readers : Fin n → ℕ) (d Kmax Omax : ℕ)

/-- **A range of the codes of the values of all shapes above a bound `m`**: the greatest number of the values of a
shape, and `m + 1`. -/
def shapeCap (m : ℕ) : ℕ :=
  max (Finset.univ.sup fun ξ : CoreShape Kmax Omax => shapeCount readers d ξ) (m + 1)

/-- The number of the values of every shape is within the range. -/
theorem shapeCount_le_shapeCap (m : ℕ) (ξ : CoreShape Kmax Omax) :
    shapeCount readers d ξ ≤ shapeCap readers d Kmax Omax m :=
  le_max_of_le_left (Finset.le_sup (f := fun ξ : CoreShape Kmax Omax => shapeCount readers d ξ)
    (Finset.mem_univ ξ))

/-- The range is above the bound. -/
theorem lt_shapeCap (m : ℕ) : m < shapeCap readers d Kmax Omax m :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)

/-- The range is positive. -/
theorem shapeCap_pos (m : ℕ) : 0 < shapeCap readers d Kmax Omax m :=
  Nat.lt_of_le_of_lt (Nat.zero_le m) (lt_shapeCap readers d Kmax Omax m)

variable {readers d Kmax Omax} {m r : ℕ}

/-- **The bounds of a range above the range of the shapes**: the codes of the values of every shape lie below it. -/
theorem shapeCount_le_of_shapeCap_le (hr : shapeCap readers d Kmax Omax m ≤ r) (ξ : CoreShape Kmax Omax) :
    shapeCount readers d ξ ≤ r :=
  le_trans (shapeCount_le_shapeCap readers d Kmax Omax m ξ) hr

/-- A range above the range of the shapes is above the bound. -/
theorem lt_of_shapeCap_le (hr : shapeCap readers d Kmax Omax m ≤ r) : m < r :=
  Nat.lt_of_lt_of_le (lt_shapeCap readers d Kmax Omax m) hr

/-- A range above the range of the shapes is positive. -/
theorem pos_of_shapeCap_le (hr : shapeCap readers d Kmax Omax m ≤ r) : 0 < r :=
  Nat.lt_of_lt_of_le (shapeCap_pos readers d Kmax Omax m) hr

end SymPlGH.Evaluation.Odd.Record
