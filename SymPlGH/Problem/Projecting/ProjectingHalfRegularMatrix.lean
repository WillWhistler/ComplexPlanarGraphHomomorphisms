module

public import SymPlGH.Problem.Projecting.ProjectingHalfRegularPhase

/-!
# The regular matrix of a projecting half

Phase-normalizing each common slice eigenvector produces a unitary
matrix `G`. The slice eigenvalue is `scale * star (G c r)`, which gives
the triangle law through the spectral bridge.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- Columns are the projections of the all-ones vector onto the common
eigenvector lines. -/
noncomputable def regularBasisMatrix
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q))) :
    Matrix (Fin q) (Fin q) ℂ :=
  fun c r => inner ℂ (b r) (onesVector q) * (b r) c

/-- The regular phase has modulus one. -/
theorem ProjectingHalf.regularPhase_star_mul_self
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (r : Fin q) :
    star (inner ℂ (b r) (onesVector q)) *
      inner ℂ (b r) (onesVector q) = 1 := by
  have hn := P.inner_ones_norm_one b values hb r
  have hns : Complex.normSq (inner ℂ (b r) (onesVector q)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn]
    norm_num
  have h := Complex.normSq_eq_conj_mul_self
    (z := inner ℂ (b r) (onesVector q))
  rw [hns] at h
  simpa [← Complex.star_def] using h.symm

/-- The regular basis matrix built from an orthonormal slice eigenbasis is unitary. -/
theorem ProjectingHalf.regularBasisMatrix_unitary_left
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r) :
    (regularBasisMatrix b).conjTranspose * regularBasisMatrix b = 1 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, regularBasisMatrix]
  let alpha (i : Fin q) := inner ℂ (b i) (onesVector q)
  have hsum :
      (∑ c : Fin q,
        star (alpha r * (b r) c) * (alpha s * (b s) c)) =
      star (alpha r) * alpha s * inner ℂ (b r) (b s) := by
    rw [PiLp.inner_apply]
    simp_rw [star_mul, RCLike.inner_apply']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    simp only [Complex.star_def]
    ring
  rw [hsum, b.inner_eq_ite]
  split_ifs with h
  · subst s
    simpa [alpha] using P.regularPhase_star_mul_self b values hb r
  · simp

/-- The regular eigenvalue law. -/
theorem ProjectingHalf.regular_eigenvalue_law
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    values c r = P.scale * star (regularBasisMatrix b c r) := by
  let alpha : ℂ := inner ℂ (b r) (onesVector q)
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
  change star (values c r)⁻¹ * alpha = P.scale * star ((b r) c) at h
  have hvalue : star (values c r)⁻¹ = values c r := by
    rw [Complex.inv_eq_conj (P.sliceEigenvalue_norm_one b values hb c r)]
    simp
  rw [hvalue] at h
  have hphase : alpha * star alpha = 1 := by
    rw [mul_comm]
    exact P.regularPhase_star_mul_self b values hb r
  change values c r = P.scale * star (alpha * (b r) c)
  calc
    values c r = (values c r * alpha) * star alpha := by
      rw [mul_assoc, hphase, mul_one]
    _ = (P.scale * star ((b r) c)) * star alpha := by rw [h]
    _ = P.scale * star (alpha * (b r) c) := by
      rw [star_mul]
      ring

/-- Each slice acts on the regular basis matrix by multiplying its columns by the eigenvalues. -/
theorem ProjectingHalf.slice_mul_regularBasisMatrix
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c a r : Fin q) :
    (P.slice c * regularBasisMatrix b) a r =
      values c r * regularBasisMatrix b a r := by
  have hentry := congrArg
    (fun v : EuclideanSpace ℂ (Fin q) => v a) (hb c r)
  change (P.slice c).mulVec (b r) a =
    values c r * (b r) a at hentry
  simp only [Matrix.mul_apply, regularBasisMatrix]
  calc
    (∑ t : Fin q,
      (P.slice c) a t *
        (inner ℂ (b r) (onesVector q) * (b r) t)) =
      inner ℂ (b r) (onesVector q) *
        (∑ t : Fin q, (P.slice c) a t * (b r) t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = inner ℂ (b r) (onesVector q) *
        ((P.slice c).mulVec (b r)) a := by rfl
    _ = values c r *
        (inner ℂ (b r) (onesVector q) * (b r) a) := by
      rw [hentry]
      ring

/-- An orthonormal slice eigenbasis gives the triangle law of the projecting half. -/
theorem ProjectingHalf.triangleLaw_of_sliceEigenbasis
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r) :
    TriangleLaw P.H (regularBasisMatrix b) := by
  apply triangleLaw_of_slice_eigen P.H (regularBasisMatrix b)
    P.symmetric (P.regularBasisMatrix_unitary_left b values hb)
    P.scale P.scale_ne_zero P.scale_sq
  intro c a r
  change (P.slice c * regularBasisMatrix b) a r =
    P.scale * star (regularBasisMatrix b c r) *
      regularBasisMatrix b a r
  rw [P.slice_mul_regularBasisMatrix b values hb c a r,
    P.regular_eigenvalue_law b values hb c r]

/-- Every column of the phase-normalized matrix sums to one. -/
theorem ProjectingHalf.regularBasisMatrix_column_sum
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (r : Fin q) :
    (∑ c : Fin q, regularBasisMatrix b c r) = 1 := by
  let alpha : ℂ := inner ℂ (b r) (onesVector q)
  have hAlpha : alpha = ∑ c : Fin q, star ((b r) c) := by
    simp [alpha, PiLp.inner_apply, onesVector]
  have hsum : (∑ c : Fin q, (b r) c) = star alpha := by
    rw [hAlpha, star_sum]
    simp
  have hphase : alpha * star alpha = 1 := by
    rw [mul_comm]
    exact P.regularPhase_star_mul_self b values hb r
  calc
    (∑ c : Fin q, regularBasisMatrix b c r) =
        ∑ c : Fin q, alpha * (b r) c := rfl
    _ = alpha * ∑ c : Fin q, (b r) c := by rw [Finset.mul_sum]
    _ = alpha * star alpha := by rw [hsum]
    _ = 1 := hphase


/-- Every row sums to one, by unitarity and the column-sum law. -/
theorem ProjectingHalf.regularBasisMatrix_row_sum
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (a : Fin q) :
    (∑ r : Fin q, regularBasisMatrix b a r) = 1 := by
  let G := regularBasisMatrix b
  have hunit : G.conjTranspose * G = 1 :=
    P.regularBasisMatrix_unitary_left b values hb
  have hright : G * G.conjTranspose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin q))).mp hunit
  have hconj (r : Fin q) : (∑ c : Fin q, star (G c r)) = 1 := by
    have h := congrArg star (P.regularBasisMatrix_column_sum b values hb r)
    simpa only [star_sum, star_one] using h
  have hGstar : G.conjTranspose.mulVec (fun _ => (1 : ℂ)) =
      (fun _ => 1) := by
    funext r
    simp only [Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, mul_one]
    exact hconj r
  have hG : G.mulVec (fun _ => (1 : ℂ)) = (fun _ => 1) := by
    calc
      G.mulVec (fun _ => (1 : ℂ)) =
          G.mulVec (G.conjTranspose.mulVec (fun _ => 1)) := by rw [hGstar]
      _ = (G * G.conjTranspose).mulVec (fun _ => 1) :=
        Matrix.mulVec_mulVec (fun _ => 1) G G.conjTranspose
      _ = (fun _ => 1) := by rw [hright]; simp
  have h := congrFun hG a
  simpa [G, Matrix.mulVec, dotProduct] using h

end SymPlGH.ProjectingSpider
