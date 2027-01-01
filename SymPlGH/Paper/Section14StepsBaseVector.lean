module

public import SymPlGH.Paper.Section14StepsDisplacementRuns

/-!
# The base vector of a displacement wire: laws (B1) and (B2) (Section 14.6, Step 4)

For a displacement wire `𝕄 = W 𝒜` of the left side its base vector is `β_𝕄 = X_0 = W E_0 / √d`, the element
with the coefficients `e₀ = Pi.single 0 1`.

* `kap_isometry`, `kap_idem`, `kap_selfAdjoint`: the array `κ_{ŷy}` of the right colour is an orthogonal
  projection for the trace form.
* `baseVector_transparent` (**(B1)**): if `κ_{ŷy}` carries `𝕄` into itself with the compressions `R_{ŷy}`, then
  `R_{ŷy} β_𝕄 = [ŷ = y] β_𝕄`: the base vector is transparent to the colour of the other side.
* `baseVector_readout` (**(B2)**): `P_{xx}[𝕄] β_𝕄 = √d (1 ⊗ k_x)(cup of 𝕄)`, where the readout on `𝕄^∨ = 𝕄^*` is
  the diagonal `k_x(Z) = Z(x, x)` and the cup is `∑_g X_g ⊗ X_g^*`, so that `(1 ⊗ k_x)(cup)` has the coefficients
  `conj X_g(x, x)`; the constant `c_𝕄 = √d` is not zero.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBaseVector

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsDisplacementRuns
open scoped ComplexConjugate ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
  (M : DisplacementWire A)

/-- The coefficients of the base vector. -/
def e₀ : Fin r → ℂ := Pi.single 0 1

/-- **(B2)** `P_{xx}[𝕄] β_𝕄 = √d (1 ⊗ k_x)(cup of 𝕄)`: the coefficients are `√d conj X_g(x, x)`. -/
theorem baseVector_readout (x : ι) : StepsDisplacement.pass M x x *ᵥ e₀ = sqd d • fun g => conj (basis M g x x) := by
  funext g
  simp only [mulVec, dotProduct, StepsDisplacement.pass, Matrix.of_apply, e₀, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  by_cases hp : A.part x = M.τ (A.part x)
  · have h0 : basis M 0 x x = (sqd d)⁻¹ * (r : ℂ)⁻¹ := by
      rw [basis, Matrix.smul_apply, WE_zero, if_pos hp, smul_eq_mul]
    rw [h0, card_eq A]
    push_cast
    have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
    have hdd : (d : ℂ) ≠ 0 := by
      have : 0 < d := Fin.pos (A.part x)
      exact_mod_cast this.ne'
    have hd : sqd d * sqd d = (d : ℂ) := sqd_sq
    have hs : sqd d ≠ 0 := fun h => by rw [h, zero_mul] at hd; exact hdd hd.symm
    field_simp
    rw [← hd]; ring
  · have hv : ∀ g, basis M g x x = 0 := fun g => by
      rw [basis, Matrix.smul_apply, WE_vanish M g x x hp, smul_zero]
    simp [hv]

/-- The constant of (B2) is not zero. -/
theorem sqd_ne_zero (A : SideAlgebra ι r d) (x : ι) : sqd d ≠ 0 := by
  have hdd : (d : ℂ) ≠ 0 := by
    have : 0 < d := Fin.pos (A.part x)
    exact_mod_cast this.ne'
  intro h
  have hd : sqd d * sqd d = (d : ℂ) := sqd_sq
  rw [h, zero_mul] at hd
  exact hdd hd.symm

/-- The trace form `⟨X, Y⟩ = tr(X^* Y)`. -/
def tf (X Y : Matrix ι ι ℂ) : ℂ := trace (Xᴴ * Y)

theorem tf_conj (X Y : Matrix ι ι ℂ) : tf Y X = conj (tf X Y) := by
  rw [tf, tf, show Yᴴ * X = (Xᴴ * Y)ᴴ by rw [conjTranspose_mul, conjTranspose_conjTranspose],
    trace_conjTranspose]
  rfl

theorem tf_eq_zero {Y : Matrix ι ι ℂ} (h : tf Y Y = 0) : Y = 0 :=
  trace_conjTranspose_mul_self_eq_zero_iff.mp h

/-- **The basis of a displacement wire is orthonormal** for the trace form. -/
theorem tf_basis [Nonempty ι] (g g' : Fin r) : tf (basis M g) (basis M g') = if g = g' then 1 else 0 := by
  have WW : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary
  have herm : ∀ h, (A.E h)ᴴ = A.E h := fun h => by
    ext a b; simp only [conjTranspose_apply]; exact E_conj h b a
  have e : (basis M g)ᴴ * basis M g' = (d : ℂ)⁻¹ • (A.E g * A.E g') := by
    simp only [basis, conjTranspose_smul, conjTranspose_mul, herm, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀]
    rw [show star (sqd d) = sqd d from conj_sqd, ← mul_inv, sqd_sq, Matrix.mul_assoc, ← Matrix.mul_assoc M.Wᴴ, WW,
      Matrix.one_mul]
  rw [tf, e, A.orth, trace_smul]
  split_ifs with h
  · subst h
    have tr : trace (A.E g) = (d : ℂ) := by
      simp only [trace, diag, E_diag, Finset.sum_const, Finset.card_univ, card_eq A, nsmul_eq_mul]
      push_cast
      have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
      field_simp
    rw [tr, smul_eq_mul]
    obtain ⟨x⟩ := ‹Nonempty ι›
    have hd : (d : ℂ) ≠ 0 := by
      have : 0 < d := Fin.pos (A.part x)
      exact_mod_cast this.ne'
    field_simp
  · simp

/-- The coefficient of an element at a basis vector. -/
theorem tf_basis_elt [Nonempty ι] (g : Fin r) (c : Fin r → ℂ) : tf (basis M g) (elt M c) = c g := by
  have hb := tf_basis M g
  simp only [tf] at hb
  simp only [tf, elt, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul, hb, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- `P'^{(a,a)}` is Hermitian. -/
theorem Pp_herm {C : Matrix ι ι ℂ} (a : ℤ) (yh y : ι) : (Pp C a a yh y)ᴴ = Pp C a a yh y := by
  ext z z'
  simp only [conjTranspose_apply, Pp, Matrix.of_apply, star_mul', star_inv₀, Complex.star_def,
    Complex.conj_conj, Complex.conj_natCast]
  ring

/-- **`κ_{ŷy}` is self-adjoint for the trace form.** -/
theorem kap_selfAdjoint {C : Matrix ι ι ℂ} (u u' : ℤ) (yh y : ι) (X Y : Matrix ι ι ℂ) :
    tf X (kap C u u' yh y Y) = tf (kap C u u' yh y X) Y := by
  simp only [tf, kap, Matrix.mul_sum, Matrix.sum_mul, trace_sum, conjTranspose_sum, conjTranspose_mul,
    Pp_herm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [show Xᴴ * (Pp C u u y' y * Y * Pp C u' u' y' yh) = (Xᴴ * Pp C u u y' y * Y) * Pp C u' u' y' yh by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **`κ_{ŷy}` is idempotent.** -/
theorem kap_idem {C : Matrix ι ι ℂ} {u u' : ℤ} (hu : (pw C u).IsHadamard) (hu' : (pw C u').IsHadamard)
    (yh y : ι) (X : Matrix ι ι ℂ) : kap C u u' yh y (kap C u u' yh y X) = kap C u u' yh y X := by
  simp only [kap, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun y'' _ => ?_
  rw [Finset.sum_eq_single y'']
  · rw [show Pp C u u y'' y * (Pp C u u y'' y * X * Pp C u' u' y'' yh) * Pp C u' u' y'' yh =
        (Pp C u u y'' y * Pp C u u y'' y) * X * (Pp C u' u' y'' yh * Pp C u' u' y'' yh) by
      simp only [Matrix.mul_assoc],
      Pp_mul_col hu hu, Pp_mul_col hu' hu']
    simp
  · intro y' _ hy
    rw [show Pp C u u y'' y * (Pp C u u y' y * X * Pp C u' u' y' yh) * Pp C u' u' y'' yh =
        (Pp C u u y'' y * Pp C u u y' y) * X * (Pp C u' u' y' yh * Pp C u' u' y'' yh) by
      simp only [Matrix.mul_assoc],
      Pp_mul_col hu hu, if_neg (Ne.symm hy)]
    simp
  · simp

/-- `P'^{(a,a)}_{ŷy} 𝟙 = [ŷ = y] 𝟙`. -/
theorem Pp_mulVec_one {C : Matrix ι ι ℂ} {a : ℤ} (hA : (pw C a).IsHadamard) (yh y : ι) :
    Pp C a a yh y *ᵥ (fun _ : ι => (1 : ℂ)) = if yh = y then (fun _ : ι => (1 : ℂ)) else (0 : ι → ℂ) := by
  funext z
  have hsum : ∑ z', conj (sig C a a y yh z') = if yh = y then (Fintype.card ι : ℂ) else 0 := by
    simp only [sig, map_mul, Complex.conj_conj]
    rw [show (∑ z', conj (pw C a z' y) * pw C a z' yh) = ∑ z', conj (pw C a z' y) * pw C a z' yh from rfl,
      had_col hA y yh]
    exact if_congr eq_comm rfl rfl
  simp only [mulVec, dotProduct, Pp, Matrix.of_apply, mul_one]
  rw [← Finset.mul_sum, hsum]
  by_cases h : yh = y
  · subst h
    have hn := card_ne_zero_of_had (ι := ι) z
    have := had_abs hA z yh
    simp only [ite_true, sig]
    rw [show pw C a z yh * conj (pw C a z yh) = conj (pw C a z yh) * pw C a z yh from mul_comm _ _, this]
    field_simp
  · simp [h]

/-- **(B1) The base vector is transparent to the colour of the other side**: if `κ_{ŷy}` (formed with the
exponents `u, u'`) carries `𝕄` into itself with the compressions `R_{ŷy}`, then `R_{ŷy} β_𝕄 = [ŷ = y] β_𝕄`. -/
theorem baseVector_transparent {C : Matrix ι ι ℂ} {u u' : ℤ} (hu : (pw C u).IsHadamard)
    (hu' : (pw C u').IsHadamard) (R : ι → ι → Matrix (Fin r) (Fin r) ℂ)
    (hR : ∀ yh y c, kap C u u' yh y (elt M c) = elt M (R yh y *ᵥ c)) (yh y : ι) :
    R yh y *ᵥ e₀ = if yh = y then e₀ else 0 := by
  have x0 : ι := yh
  have : Nonempty ι := ⟨yh⟩
  have X0 : elt M e₀ = basis M 0 := by simp [elt, e₀, Pi.single_apply]
  set K := kap C u u' yh y (basis M 0) with hK
  have hKR : K = elt M (R yh y *ᵥ e₀) := by rw [hK, ← X0, hR]
  -- the coefficient of `β_𝕄` in `κ(β_𝕄)` is `[ŷ = y]`
  have one : K *ᵥ (fun _ => (1 : ℂ)) = (if yh = y then (sqd d)⁻¹ else 0) • (fun _ => (1 : ℂ)) := by
    have hb : basis M 0 *ᵥ (fun _ => (1 : ℂ)) = (sqd d)⁻¹ • (fun _ => (1 : ℂ)) := by
      rw [basis_mulVec_one, if_pos rfl]
    rw [hK, kap, Matrix.sum_mulVec, Finset.sum_eq_single yh (fun y' _ h => by
      rw [← mulVec_mulVec, Pp_mulVec_one hu', if_neg h, mulVec_zero]) (by simp)]
    rw [← mulVec_mulVec, Pp_mulVec_one hu', if_pos rfl, ← mulVec_mulVec, hb, mulVec_smul, Pp_mulVec_one hu]
    split_ifs <;> simp
  have coef0 : (R yh y *ᵥ e₀) 0 = if yh = y then 1 else 0 := by
    have h2 : elt M (R yh y *ᵥ e₀) *ᵥ (fun _ => (1 : ℂ)) = (R yh y *ᵥ e₀) 0 • (sqd d)⁻¹ • (fun _ => (1 : ℂ)) := by
      simp only [elt, Matrix.sum_mulVec, smul_mulVec, basis_mulVec_one, smul_ite, smul_zero]
      rw [Finset.sum_ite_eq']
      simp
    rw [← hKR, one] at h2
    have := congrFun h2 x0
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at this
    have hs : (sqd d)⁻¹ ≠ 0 := inv_ne_zero (sqd_ne_zero A x0)
    split_ifs at this ⊢ with h
    · rcases mul_left_eq_self₀.mp this.symm with h1 | h1
      · exact h1
      · exact absurd h1 hs
    · rcases mul_eq_zero.mp this.symm with h1 | h1
      · exact h1
      · exact absurd h1 hs
  -- `κ` is an orthogonal projection, so `κ(β_𝕄) = [ŷ = y] β_𝕄`
  have t0K : tf (basis M 0) K = if yh = y then 1 else 0 := by rw [hKR, tf_basis_elt, coef0]
  have tKK : tf K K = if yh = y then 1 else 0 := by
    have := kap_selfAdjoint (C := C) u u' yh y (basis M 0) K
    rw [hK, kap_idem hu hu'] at this
    rw [← this, ← hK, t0K]
  have hKδ : K = (if yh = y then (1 : ℂ) else 0) • basis M 0 := by
    split_ifs with h
    · rw [if_pos h] at t0K tKK
      have tK0 : tf K (basis M 0) = 1 := by rw [tf_conj, t0K, map_one]
      have t00 : tf (basis M 0) (basis M 0) = 1 := by rw [tf_basis, if_pos rfl]
      have hz : tf (K - basis M 0) (K - basis M 0) = 0 := by
        simp only [tf, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub] at tKK tK0 t0K t00 ⊢
        rw [tKK, tK0, t0K, t00]; ring
      rw [one_smul]
      exact sub_eq_zero.mp (tf_eq_zero hz)
    · rw [if_neg h] at tKK
      rw [zero_smul]
      exact tf_eq_zero tKK
  -- the coefficients
  have hc : R yh y *ᵥ e₀ - (if yh = y then e₀ else 0) = 0 := by
    apply col_zero M _ x0
    intro a
    have hsub : elt M (R yh y *ᵥ e₀ - (if yh = y then e₀ else 0)) =
        elt M (R yh y *ᵥ e₀) - elt M (if yh = y then e₀ else 0) := by
      simp only [elt, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have hδ : elt M (if yh = y then e₀ else 0) = (if yh = y then (1 : ℂ) else 0) • basis M 0 := by
      split_ifs
      · rw [X0, one_smul]
      · simp [elt]
    rw [hsub, ← hKR, hδ, hKδ, sub_self]
    rfl
  exact sub_eq_zero.mp hc

end SymPlGH.Paper.StepsBaseVector
