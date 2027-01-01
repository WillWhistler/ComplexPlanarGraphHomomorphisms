module

public import SymPlGH.Evaluation.Odd.Detectors.Neutrality

/-!
# The first density channel: `a⁻ = I` (Lemma 15.16, Step 1)

The proof of Lemma 15.16: put `C := Y ⊗ Yᵛ = End(Y)`, `k := dim Y`,
`R : D ⊗ C → C ⊗ D` the cable of `c` and of its genuine mate, with `R(η ⊗ z) = z ⊗ η` (the unit
flips), and `R_(p_t)` the right multiplication by `p_t` on `C`, a projection of rank `k`. With
`P⁻ := R^*(R_(p_t) ⊗ I)R`, the operator `a⁻ := k⁻¹ Tr_C P⁻` is positive on `D`; since `P⁻(η ⊗ z)
= R^*(R_(p_t) ⊗ I)(z ⊗ η) = η ⊗ z p_t`, we get `a⁻ η = η` and `Tr a⁻ = dim D`; by the powers rule its
nonzero eigenvalues are one number, which is one at `η`, so `a⁻ = I`.

Coordinates: the probe `D` on `δ`, the word `Y` on `υ`, `C = End(Y)` on `υ × υ` (matrix entries),
`R` a matrix `(υ × υ) × δ ← δ × (υ × υ)`. The right multiplication by `p` on `C` is
`rightMul p = 1 ⊗ pᵀ`.

* `rightMul_projection`, `trace_rightMul`: `R_p` is an orthogonal projection of trace `k` for a
  projection `p` of trace one;
* `densityMinus_tensor`: `P⁻(η ⊗ z) = η ⊗ z p` from the unit flip and the unitarity of `R`;
* `aMinus_fix`, `trace_aMinus`, `aMinus_posSemidef`: `a⁻ η = η`, `Tr a⁻ = dim D`, `a⁻ ≥ 0`;
* `aMinus_eq_one`: with the powers rule (finitely many rays of the powers of `a⁻`, the actual serial
  powers), `a⁻ = I` (`eq_one_of_fixed_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Density

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker ComplexOrder BigOperators

variable {δ υ : Type} [Fintype δ] [DecidableEq δ] [Fintype υ] [DecidableEq υ]

/-- The right multiplication by `p` on `End(Y)`, in matrix entries: `(z p)(i, j)`. -/
def rightMul (p : Matrix υ υ ℂ) : Matrix (υ × υ) (υ × υ) ℂ := (1 : Matrix υ υ ℂ) ⊗ₖ pᵀ

/-- Right multiplication by an orthogonal projection is an orthogonal projection. -/
theorem rightMul_projection {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) :
    IsOrthProjection (rightMul p) := by
  refine IsOrthProjection.kronecker IsOrthProjection.one ⟨?_, ?_⟩
  · rw [← transpose_mul, hp.idempotent]
  · rw [show (pᵀ)ᴴ = (pᴴ)ᵀ by ext; simp, hp.hermitian]

/-- Right multiplication by a matrix of trace one has trace the dimension. -/
theorem trace_rightMul {p : Matrix υ υ ℂ} (hp : trace p = 1) :
    trace (rightMul p) = Fintype.card υ := by
  rw [rightMul, trace_kronecker, trace_one, trace_transpose, hp, mul_one]

/-- The density projection `P⁻ = R^*(R_p ⊗ I)R` on `D ⊗ C`. -/
def densityMinus (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (p : Matrix υ υ ℂ) :
    Matrix (δ × (υ × υ)) (δ × (υ × υ)) ℂ :=
  Rᴴ * (rightMul p ⊗ₖ (1 : Matrix δ δ ℂ)) * R

/-- The partial trace over `C` of `P⁻`. -/
def traceC (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (p : Matrix υ υ ℂ) : Matrix δ δ ℂ :=
  Matrix.of fun x x' => ∑ c, densityMinus R p (x, c) (x', c)

/-- `a⁻ = k⁻¹ Tr_C P⁻`. -/
def aMinus (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (p : Matrix υ υ ℂ) : Matrix δ δ ℂ :=
  (((Fintype.card υ : ℝ)⁻¹ : ℝ) : ℂ) • traceC R p

/-- The tensor of a vector of `D` and a vector of `C`. -/
def tens (η : δ → ℂ) (z : υ × υ → ℂ) : δ × (υ × υ) → ℂ := fun q => η q.1 * z q.2

/-- The tensor in the other order. -/
def tens' (z : υ × υ → ℂ) (η : δ → ℂ) : (υ × υ) × δ → ℂ := fun q => z q.1 * η q.2

/-- The unit flip of the cable: `R(η ⊗ z) = z ⊗ η`. -/
def UnitFlip (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) (η : δ → ℂ) : Prop :=
  ∀ z, R *ᵥ tens η z = tens' z η

/-- `M ⊗ₖ 1` acts on a tensor `z ⊗ η` as `(M z) ⊗ η`. -/
theorem kron_one_mulVec (M : Matrix (υ × υ) (υ × υ) ℂ) (z : υ × υ → ℂ) (η : δ → ℂ) :
    (M ⊗ₖ (1 : Matrix δ δ ℂ)) *ᵥ tens' z η = tens' (M *ᵥ z) η := by
  funext ⟨c, x⟩
  simp only [mulVec, dotProduct, tens']
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [kroneckerMap_apply, one_apply_eq, mul_one]; ring
  · intro x' _ hx; simp [kroneckerMap_apply, one_apply_ne (Ne.symm hx)]
  · simp

/-- `P⁻(η ⊗ z) = η ⊗ z p`. -/
theorem densityMinus_tensor {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ} (unitary : Rᴴ * R = 1)
    {η : δ → ℂ} (flip : UnitFlip R η) (p : Matrix υ υ ℂ) (z : υ × υ → ℂ) :
    densityMinus R p *ᵥ tens η z = tens η (rightMul p *ᵥ z) := by
  have back : ∀ z', Rᴴ *ᵥ tens' z' η = tens η z' := by
    intro z'
    rw [← flip z', mulVec_mulVec, unitary, one_mulVec]
  rw [densityMinus, ← mulVec_mulVec, ← mulVec_mulVec, flip, kron_one_mulVec, back]

/-- The diagonal sum of the right multiplication matrix is its trace. -/
theorem trace_rightMul_entries (p : Matrix υ υ ℂ) :
    ∑ c, rightMul p c c = trace (rightMul p) := rfl

/-- **`a⁻ η = η`.** -/
theorem aMinus_fix {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ} (unitary : Rᴴ * R = 1)
    {η : δ → ℂ} (flip : UnitFlip R η) {p : Matrix υ υ ℂ} (hp : trace p = 1) :
    aMinus R p *ᵥ η = η := by
  have hk : (Fintype.card υ : ℂ) ≠ 0 := by
    intro h0
    have hυ : IsEmpty υ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at hp
    exact zero_ne_one hp
  have slice : ∀ (x : δ) (c : υ × υ), ∑ x', densityMinus R p (x, c) (x', c) * η x' =
      η x * rightMul p c c := by
    intro x c
    have e := congrFun (densityMinus_tensor unitary flip p (Pi.single c 1)) (x, c)
    simp only [mulVec, dotProduct, tens, Fintype.sum_prod_type, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [← e]
  have inner : traceC R p *ᵥ η = (Fintype.card υ : ℂ) • η := by
    funext x
    simp only [traceC, mulVec, dotProduct, of_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [slice]
    rw [← Finset.mul_sum, trace_rightMul_entries, trace_rightMul hp, mul_comm]
  rw [aMinus, Matrix.smul_mulVec, inner, smul_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀ hk, one_smul]

/-- **`Tr a⁻ = dim D`.** -/
theorem trace_aMinus {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ} (unitary : R * Rᴴ = 1)
    {p : Matrix υ υ ℂ} (hp : trace p = 1) (hk : (Fintype.card υ : ℂ) ≠ 0) :
    trace (aMinus R p) = Fintype.card δ := by
  have tP : trace (densityMinus R p) = Fintype.card υ * Fintype.card δ := by
    rw [densityMinus, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, unitary, Matrix.mul_one,
      trace_kronecker, trace_rightMul hp, trace_one]
  have tr : trace (traceC R p) = trace (densityMinus R p) := by
    simp only [trace, diag, traceC, of_apply]
    rw [Fintype.sum_prod_type]
  rw [aMinus, trace_smul, tr, tP, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

/-- **`a⁻ ≥ 0`.** -/
theorem aMinus_posSemidef (R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ) {p : Matrix υ υ ℂ}
    (hp : IsOrthProjection p) : (aMinus R p).PosSemidef := by
  have hQ := (rightMul_projection hp).kronecker (IsOrthProjection.one (n := δ))
  have hP : (densityMinus R p).PosSemidef := by
    have : densityMinus R p = ((rightMul p ⊗ₖ (1 : Matrix δ δ ℂ)) * R)ᴴ *
        ((rightMul p ⊗ₖ (1 : Matrix δ δ ℂ)) * R) := by
      rw [conjTranspose_mul, hQ.hermitian, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ R,
        hQ.idempotent, densityMinus, Matrix.mul_assoc]
    rw [this]
    exact posSemidef_conjTranspose_mul_self _
  have sum : traceC R p =
      ∑ c, (densityMinus R p).submatrix (fun x => (x, c)) (fun x => (x, c)) := by
    ext x x'
    simp [traceC, Matrix.sum_apply]
  rw [aMinus, sum]
  exact PosSemidef.smul (posSemidef_sum _ fun c _ => hP.submatrix _)
    (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- **(Lemma 15.16): `a⁻ = I`**, from the powers rule (finitely many rays of the powers of the
actual operator `a⁻`). -/
theorem aMinus_eq_one {R : Matrix ((υ × υ) × δ) (δ × (υ × υ)) ℂ} (unitary : Rᴴ * R = 1)
    (unitary' : R * Rᴴ = 1) {η : δ → ℂ} (hη : η ≠ 0) (flip : UnitFlip R η)
    {p : Matrix υ υ ℂ} (hp : IsOrthProjection p) (tp : trace p = 1)
    (finite : FinitePowerRays (aMinus R p)) : aMinus R p = 1 := by
  have hk : (Fintype.card υ : ℂ) ≠ 0 := by
    intro h0
    have hυ : IsEmpty υ := Fintype.card_eq_zero_iff.mp (by exact_mod_cast h0)
    rw [trace, Finset.univ_eq_empty, Finset.sum_empty] at tp
    exact zero_ne_one tp
  exact eq_one_of_fixed_trace (aMinus_posSemidef R hp) finite hη (aMinus_fix unitary flip tp)
    (trace_aMinus unitary' tp hk)

end SymPlGH.Evaluation.Odd.Detectors.Density
