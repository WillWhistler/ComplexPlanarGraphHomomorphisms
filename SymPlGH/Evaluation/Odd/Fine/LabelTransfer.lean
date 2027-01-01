module

public import Mathlib

/-!
# The transfer of one opened host to another through their labels (Lemma 15.16)

Lemma 15.16 (`Θ := G^*`, and `G` is an algebra isomorphism from the fine host
`C := D_R ⊗ D_L` onto `Z`, whichever order of the chart is used).

Two openings of the labels `Λ` of one algebra `(μ, u)`, `L₀ : Λ → H₀` and `L₁ : Λ → H₁`, carrying `μ` and `u` to the
flat products and units `(m₀, u₀)`, `(m₁, u₁)` of the two hosts, with `L₀ᴴ L₀ = s₀ 1` and `L₁ᴴ L₁ = s₁ 1`:

* `labelOnto_of_card`: when `H₀` has as many coordinates as `Λ`, `L₀` is a multiple of a unitary, `L₀ L₀ᴴ = s₀ 1`;
* `labelTransfer`: `Θ := s₀⁻¹ L₁ L₀ᴴ : H₀ → H₁`;
* when `L₀ L₀ᴴ = s₀ 1`: `Θᴴ Θ = (s₁ / s₀) 1` (`labelTransfer_iso`), `Θ m₀ = m₁ (Θ ⊗ Θ)` (`labelTransfer_mul`),
  `Θ u₀ = u₁` (`labelTransfer_unit`), `Θ Θᴴ = s₀⁻¹ L₁ L₁ᴴ` (`labelTransfer_range`), and for a projection `P` of
  `H₁` with `L₁ᴴ P L₁ = c 1`: `Θᴴ P Θ = (c / s₀) 1` (`labelTransfer_cutIso`).

Without `L₀ L₀ᴴ = s₀ 1` the labels are a proper part of `H₀` (`labelCard_le_of_iso`), and no isometric multiple of
`H₀` lands in the range of `L₁` when `H₁`'s labels are fewer than the coordinates of `H₀` (`labelCard_le_of_transfer`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix
open scoped Kronecker

variable {Λ ι₀ ι₁ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁]
  [DecidableEq ι₁]

/-- A scaled isometry between index types of the same size is a scaled unitary. -/
theorem labelOnto_of_card {L : Matrix ι₀ Λ ℂ} {s : ℂ} (hs : s ≠ 0) (hiso : Lᴴ * L = s • 1)
    (hcard : Fintype.card ι₀ = Fintype.card Λ) : L * Lᴴ = s • 1 := by
  have e : ι₀ ≃ Λ := Fintype.equivOfCardEq hcard
  have h1 : (s⁻¹ • Lᴴ) * L = 1 := by rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h2 : L * (s⁻¹ • Lᴴ) = 1 := (mul_eq_one_comm_of_equiv e.symm).mp h1
  rw [Matrix.mul_smul] at h2
  calc L * Lᴴ = s • (s⁻¹ • (L * Lᴴ)) := by rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
    _ = s • 1 := by rw [h2]

/-- A scaled isometry has at least as many target coordinates as source coordinates. -/
theorem labelCard_le_of_iso {L : Matrix ι₀ Λ ℂ} {s : ℂ} (hs : s ≠ 0) (hiso : Lᴴ * L = s • 1) :
    Fintype.card Λ ≤ Fintype.card ι₀ := by
  have h1 : (s⁻¹ • Lᴴ) * L = 1 := by rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hr : (1 : Matrix Λ Λ ℂ).rank ≤ L.rank := by
    rw [← h1]; exact Matrix.rank_mul_le_right _ _
  rw [Matrix.rank_one] at hr
  exact hr.trans (Matrix.rank_le_card_height L)

/-- **The transfer of the host `H₀` to the host `H₁` through the labels**: `Θ := s₀⁻¹ L₁ L₀ᴴ`. -/
def labelTransfer (L₀ : Matrix ι₀ Λ ℂ) (L₁ : Matrix ι₁ Λ ℂ) (s₀ : ℂ) : Matrix ι₁ ι₀ ℂ :=
  s₀⁻¹ • (L₁ * L₀ᴴ)

variable {L₀ : Matrix ι₀ Λ ℂ} {L₁ : Matrix ι₁ Λ ℂ} {s₀ s₁ : ℝ}

/-- The adjoint of the label transfer between `L₀` and `L₁` with scale `s₀` is `s₀⁻¹ • (L₀ * L₁ᴴ)`. -/
theorem labelTransfer_adj :
    (labelTransfer L₀ L₁ (s₀ : ℂ))ᴴ = ((s₀ : ℂ))⁻¹ • (L₀ * L₁ᴴ) := by
  rw [labelTransfer, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀,
    Complex.star_def, Complex.conj_ofReal]

/-- **The transfer is a scaled isometry**: `Θᴴ Θ = (s₁ / s₀) 1`. -/
theorem labelTransfer_iso (hs₀ : (s₀ : ℂ) ≠ 0) (hco₀ : L₀ * L₀ᴴ = (s₀ : ℂ) • 1)
    (hiso₁ : L₁ᴴ * L₁ = (s₁ : ℂ) • 1) :
    (labelTransfer L₀ L₁ (s₀ : ℂ))ᴴ * labelTransfer L₀ L₁ (s₀ : ℂ) = (((s₁ / s₀ : ℝ)) : ℂ) • 1 := by
  rw [labelTransfer_adj, labelTransfer, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : L₀ * L₁ᴴ * (L₁ * L₀ᴴ) = (s₁ : ℂ) • (L₀ * L₀ᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L₁ᴴ, hiso₁, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [e, hco₀, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The range of the transfer is the range of `L₁`**: `Θ Θᴴ = s₀⁻¹ L₁ L₁ᴴ`. -/
theorem labelTransfer_range (hs₀ : (s₀ : ℂ) ≠ 0) (hiso₀ : L₀ᴴ * L₀ = (s₀ : ℂ) • 1) :
    labelTransfer L₀ L₁ (s₀ : ℂ) * (labelTransfer L₀ L₁ (s₀ : ℂ))ᴴ = ((s₀ : ℂ))⁻¹ • (L₁ * L₁ᴴ) := by
  rw [labelTransfer_adj, labelTransfer, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : L₁ * L₀ᴴ * (L₀ * L₁ᴴ) = (s₀ : ℂ) • (L₁ * L₁ᴴ) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc L₀ᴴ, hiso₀, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [e, smul_smul]
  congr 1
  field_simp

/-- **The transfer cut by a projection of `H₁` is a scaled isometry** when `L₁` is one after the cut. -/
theorem labelTransfer_cutIso (hs₀ : (s₀ : ℂ) ≠ 0) (hco₀ : L₀ * L₀ᴴ = (s₀ : ℂ) • 1) (Pc : Matrix ι₁ ι₁ ℂ)
    {c : ℝ} (hcut : L₁ᴴ * Pc * L₁ = (c : ℂ) • 1) :
    (labelTransfer L₀ L₁ (s₀ : ℂ))ᴴ * Pc * labelTransfer L₀ L₁ (s₀ : ℂ) = (((c / s₀ : ℝ)) : ℂ) • 1 := by
  rw [labelTransfer_adj, labelTransfer, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : L₀ * L₁ᴴ * Pc * (L₁ * L₀ᴴ) = (c : ℂ) • (L₀ * L₀ᴴ) := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc L₀, Matrix.mul_assoc L₀, hcut,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [e, hco₀, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The transfer carries the unit of `H₀` to the unit of `H₁`.** -/
theorem labelTransfer_unit (hs₀ : (s₀ : ℂ) ≠ 0) (hiso₀ : L₀ᴴ * L₀ = (s₀ : ℂ) • 1) {u : Matrix Λ Unit ℂ}
    {u₀ : Matrix ι₀ Unit ℂ} {u₁ : Matrix ι₁ Unit ℂ} (hu₀ : L₀ * u = u₀) (hu₁ : L₁ * u = u₁) :
    labelTransfer L₀ L₁ (s₀ : ℂ) * u₀ = u₁ := by
  rw [labelTransfer, Matrix.smul_mul, ← hu₀, Matrix.mul_assoc, ← Matrix.mul_assoc L₀ᴴ, hiso₀, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs₀, one_smul, hu₁]

/-- **The transfer carries the product of `H₀` to the product of `H₁`**: `Θ m₀ = m₁ (Θ ⊗ Θ)`. -/
theorem labelTransfer_mul (hs₀ : (s₀ : ℂ) ≠ 0) (hiso₀ : L₀ᴴ * L₀ = (s₀ : ℂ) • 1)
    (hco₀ : L₀ * L₀ᴴ = (s₀ : ℂ) • 1) {μ : Matrix Λ (Λ × Λ) ℂ} {m₀ : Matrix ι₀ (ι₀ × ι₀) ℂ}
    {m₁ : Matrix ι₁ (ι₁ × ι₁) ℂ} (hm₀ : L₀ * μ = m₀ * (L₀ ⊗ₖ L₀)) (hm₁ : L₁ * μ = m₁ * (L₁ ⊗ₖ L₁)) :
    HMul.hMul (labelTransfer L₀ L₁ (s₀ : ℂ)) m₀ =
      HMul.hMul m₁ (labelTransfer L₀ L₁ (s₀ : ℂ) ⊗ₖ labelTransfer L₀ L₁ (s₀ : ℂ)) := by
  -- `m₀ = s₀⁻² L₀ μ (L₀ᴴ ⊗ L₀ᴴ)`, from `L₀ L₀ᴴ = s₀ 1`.
  have hm₀' : m₀ = ((s₀ : ℂ))⁻¹ • ((s₀ : ℂ))⁻¹ • (L₀ * μ * (L₀ᴴ ⊗ₖ L₀ᴴ)) := by
    rw [hm₀, Matrix.mul_assoc, ← mul_kronecker_mul, hco₀, smul_kronecker, kronecker_smul, one_kronecker_one,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul, smul_smul]
    rw [show ((s₀ : ℂ))⁻¹ * ((s₀ : ℂ))⁻¹ * (s₀ : ℂ) * (s₀ : ℂ) = 1 by field_simp, one_smul]
  have e : L₁ * L₀ᴴ * (L₀ * μ * (L₀ᴴ ⊗ₖ L₀ᴴ)) = (s₀ : ℂ) • (m₁ * ((L₁ * L₀ᴴ) ⊗ₖ (L₁ * L₀ᴴ))) := by
    rw [Matrix.mul_assoc L₁, ← Matrix.mul_assoc L₀ᴴ, ← Matrix.mul_assoc L₀ᴴ, hiso₀, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hm₁, Matrix.mul_assoc,
      ← mul_kronecker_mul]
  have hl : HMul.hMul (labelTransfer L₀ L₁ (s₀ : ℂ)) m₀ =
      (((s₀ : ℂ))⁻¹ * ((s₀ : ℂ))⁻¹) • (m₁ * ((L₁ * L₀ᴴ) ⊗ₖ (L₁ * L₀ᴴ))) := by
    rw [hm₀', labelTransfer, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, e, smul_smul, smul_smul,
      smul_smul]
    congr 1
    field_simp
  have hr : HMul.hMul m₁ (labelTransfer L₀ L₁ (s₀ : ℂ) ⊗ₖ labelTransfer L₀ L₁ (s₀ : ℂ)) =
      (((s₀ : ℂ))⁻¹ * ((s₀ : ℂ))⁻¹) • (m₁ * ((L₁ * L₀ᴴ) ⊗ₖ (L₁ * L₀ᴴ))) := by
    rw [labelTransfer, smul_kronecker, kronecker_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul]
  rw [hl, hr]

/-- **An isometric multiple of `H₀` into the range of `L₁`** forces `H₀` to have no more coordinates than the
labels. -/
theorem labelCard_le_of_transfer {Θ : Matrix ι₁ ι₀ ℂ} {κ : ℂ} (hκ : κ ≠ 0) (hiso : Θᴴ * Θ = κ • 1)
    {Q : Matrix ι₁ ι₁ ℂ} (hQ : Q * Θ = Θ) {X : Matrix ι₁ Λ ℂ} {Y : Matrix Λ ι₁ ℂ} (hQXY : Q = X * Y) :
    Fintype.card ι₀ ≤ Fintype.card Λ := by
  have h1 : (κ⁻¹ • Θᴴ) * Θ = 1 := by rw [Matrix.smul_mul, hiso, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have hr : (1 : Matrix ι₀ ι₀ ℂ).rank ≤ Θ.rank := by
    rw [← h1]; exact Matrix.rank_mul_le_right _ _
  rw [Matrix.rank_one] at hr
  have hΘ : Θ = X * (Y * Θ) := by rw [← Matrix.mul_assoc, ← hQXY, hQ]
  have h2 : Θ.rank ≤ Fintype.card Λ := by
    rw [hΘ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width X)
  exact hr.trans h2

end SymPlGH.Evaluation.Odd.Fine
