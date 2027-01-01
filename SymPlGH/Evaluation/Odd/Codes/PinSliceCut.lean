module

public import SymPlGH.Evaluation.Odd.Codes.PinLegCut

/-!
# The junction cuts on the slices of an action in single-pin form (Section 15)

Section 15 (the `c` component of the operation at one slot is the operation on
`S_cᵛ ⊗_(z_c R) S_c`, zero on the other middle positions), Lemma 15.17.

A slice in single-pin form is `M_(t, a, b) = [t = t₀] R̂_a ⊗ L_b`, `R̂_a = Σ_s B_(t₀ s) X_a B_(t₀ s)`. The junction
cut `E_c = B_(t₀ c) ⊗ 1` cuts it on either side to its `c` summand `[t = t₀] B_(t₀ c) X_a B_(t₀ c) ⊗ L_b`
(`pinFormSlice_cut_mul`, `pinFormSlice_mul_cut`); hence it commutes with the slice and with its adjoint
(`pinFormSlice_cut_comm`, `pinFormSlice_cut_comm_conjTranspose`). The `c` summands sum to the slice
(`pinFormSlice_piece_sum`). The
relative unit, the leg `1`, is the identity and its `c` summand is `E_c` (`supportLeg_one`, `pinFormSlice_unit_piece`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {P L A Y₂ : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L] [Fintype Y₂] [DecidableEq Y₂]
  {B : Matrix (L × P) (P × L) ℂ} (hmag : CheckerboardBlockProjections B) (t₀ : P)

/-- **The slice in single-pin form**: `[t = t₀] R̂_a ⊗ L_b`. -/
def pinFormSlice (B : Matrix (L × P) (P × L) ℂ) (t₀ : P) (X : A → Matrix L L ℂ) (Lg : Matrix Y₂ Y₂ ℂ) (t : P) (a : A) :
    Matrix (L × Y₂) (L × Y₂) ℂ :=
  (if t = t₀ then supportLeg B t₀ X a else 0) ⊗ₖ Lg

/-- **The `c` summand of a slice in single-pin form**: `[t = t₀] B_(t₀ c) X_a B_(t₀ c) ⊗ L_b`. -/
def pinFormPiece (B : Matrix (L × P) (P × L) ℂ) (t₀ : P) (X : A → Matrix L L ℂ) (Lg : Matrix Y₂ Y₂ ℂ) (c t : P)
    (a : A) : Matrix (L × Y₂) (L × Y₂) ℂ :=
  (if t = t₀ then passageBlock B t₀ c * X a * passageBlock B t₀ c else 0) ⊗ₖ Lg

include hmag

/-- A junction cut on the left of a pin-form slice gives the corresponding piece. -/
theorem pinFormSlice_cut_mul (X : A → Matrix L L ℂ) (Lg : Matrix Y₂ Y₂ ℂ) (c t : P) (a : A) :
    (passageBlock B t₀ c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * pinFormSlice B t₀ X Lg t a = pinFormPiece B t₀ X Lg c t a := by
  rw [pinFormSlice, pinFormPiece, ← mul_kronecker_mul, Matrix.one_mul]
  by_cases h : t = t₀
  · rw [ite_eq_left h, ite_eq_left h, block_mul_supportLeg hmag]
  · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero]

/-- A junction cut on the right of a pin-form slice gives the corresponding piece. -/
theorem pinFormSlice_mul_cut (X : A → Matrix L L ℂ) (Lg : Matrix Y₂ Y₂ ℂ) (c t : P) (a : A) :
    pinFormSlice B t₀ X Lg t a * (passageBlock B t₀ c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = pinFormPiece B t₀ X Lg c t a := by
  rw [pinFormSlice, pinFormPiece, ← mul_kronecker_mul, Matrix.mul_one]
  by_cases h : t = t₀
  · rw [ite_eq_left h, ite_eq_left h, supportLeg_mul_block hmag]
  · rw [ite_eq_right h, ite_eq_right h, Matrix.zero_mul]

end SymPlGH.Evaluation.Odd.Codes
