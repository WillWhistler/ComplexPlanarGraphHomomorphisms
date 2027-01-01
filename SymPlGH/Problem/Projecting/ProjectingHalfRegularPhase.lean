module

public import SymPlGH.Problem.Projecting.ProjectingHalfSliceEigenbasis

/-!
# Phases of a projecting-half eigenbasis

Each slice is unitary and sends the all-ones vector to a scaled
coordinate vector. For any common orthonormal eigenbasis, this forces
the coefficient of the all-ones vector in every basis direction to
have modulus one. These coefficients normalize the regular matrix.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- On a common eigenbasis of the slice operators, the adjoint of a slice acts by the inverse
    eigenvalue. -/
theorem ProjectingHalf.sliceLin_adjoint_apply_eigenbasis
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    (P.sliceLin c).adjoint (b r) = (values c r)⁻¹ • b r := by
  have hne : values c r ≠ 0 := by
    intro hz
    have h := P.sliceEigenvalue_norm_one b values hb c r
    simp [hz] at h
  have hunit : (P.sliceLin c).adjoint (P.sliceLin c (b r)) = b r := by
    have h := congrArg (fun f : EuclideanSpace ℂ (Fin q) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin q) => f (b r)) (P.sliceLin_unitary_left c)
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  calc
    (P.sliceLin c).adjoint (b r) =
        (values c r)⁻¹ • (values c r • (P.sliceLin c).adjoint (b r)) := by
      simp [smul_smul, hne]
    _ = (values c r)⁻¹ • b r := by
      rw [← map_smul]
      exact congrArg (fun x => (values c r)⁻¹ • x) (hb c r ▸ hunit)

/-- The pairing of an eigenvector with the all-ones vector has the modulus of the scale times a
    coordinate. -/
theorem ProjectingHalf.inner_ones_norm_eq_scale_coord
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    ‖inner ℂ (b r) (onesVector q)‖ = ‖P.scale‖ * ‖(b r) c‖ := by
  have h := LinearMap.adjoint_inner_left
    (P.sliceLin c) (onesVector q) (b r)
  rw [P.sliceLin_adjoint_apply_eigenbasis b values hb c r,
    inner_smul_left] at h
  have hη : P.sliceLin c (onesVector q) =
      P.scale • (EuclideanSpace.basisFun (Fin q) ℂ c) :=
    P.slice_action_on_ones c
  rw [hη, inner_smul_right] at h
  have hbasis : inner ℂ (b r) (EuclideanSpace.basisFun (Fin q) ℂ c) =
      star ((b r) c) := by
    rw [← inner_conj_symm]
    simp only [EuclideanSpace.basisFun_inner, starRingEnd_apply]
  rw [hbasis] at h
  simp only [starRingEnd_apply] at h
  have hn := congrArg norm h
  simp only [norm_mul, norm_star, norm_inv] at hn
  rw [P.sliceEigenvalue_norm_one b values hb c r] at hn
  simpa using hn

/-- The scale has squared modulus `q`. -/
theorem ProjectingHalf.scale_norm_sq (P : ProjectingHalf q) :
    ‖P.scale‖ ^ 2 = (q : ℝ) := by
  have h : ((Complex.normSq P.scale : ℝ) : ℂ) = (q : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [← Complex.star_def, P.scale_real, pow_two] using P.scale_sq
  have hreal : Complex.normSq P.scale = (q : ℝ) := by
    exact_mod_cast h
  simpa only [Complex.normSq_eq_norm_sq] using hreal

/-- The phase used to normalize a common eigenvector has modulus one. -/
theorem ProjectingHalf.inner_ones_norm_one
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (r : Fin q) : ‖inner ℂ (b r) (onesVector q)‖ = 1 := by
  let alpha := inner ℂ (b r) (onesVector q)
  have hsum : (q : ℝ) * ‖alpha‖ ^ 2 = ‖P.scale‖ ^ 2 := by
    calc
      _ = ∑ c : Fin q, ‖alpha‖ ^ 2 := by simp [nsmul_eq_mul]
      _ = ∑ c : Fin q, (‖P.scale‖ * ‖(b r) c‖) ^ 2 := by
        apply Finset.sum_congr rfl
        intro c _
        rw [P.inner_ones_norm_eq_scale_coord b values hb c r]
      _ = ‖P.scale‖ ^ 2 * ∑ c : Fin q, ‖(b r) c‖ ^ 2 := by
        simp_rw [mul_pow]
        rw [Finset.mul_sum]
      _ = ‖P.scale‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 r]
        ring
  have hq : (q : ℝ) ≠ 0 := by
    have hnat : q ≠ 0 := by
      have h := P.order_ge_two
      omega
    exact_mod_cast hnat
  have hsq : ‖alpha‖ ^ 2 = 1 := by
    apply mul_left_cancel₀ hq
    simpa [P.scale_norm_sq] using hsum
  have hnonneg := norm_nonneg alpha
  dsimp [alpha] at *
  nlinarith

end SymPlGH.ProjectingSpider
