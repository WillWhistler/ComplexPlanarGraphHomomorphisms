module

public import SymPlGH.Problem.Projecting.ProjectingHalfRegularMatrix

/-!
# The scaled regular Hadamard block of a projecting half

The regular matrix `G` is unitary. Scaling it by the square root of the
order produces the bipartite block `F`: its entries have modulus one,
its rows and columns are orthogonal, and every row and column sums to
the scale.
-/

@[expose] public section

namespace SymPlGH.ProjectingSpider

variable {q : ℕ}

/-- The regular bipartite block `F = scale • G`. -/
noncomputable def ProjectingHalf.scaledRegularMatrix
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q))) :
    Matrix (Fin q) (Fin q) ℂ :=
  P.scale • regularBasisMatrix b

/-- The scaled regular matrix has unimodular entries. -/
theorem ProjectingHalf.scaledRegularMatrix_entry_norm_one
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    ‖P.scaledRegularMatrix b c r‖ = 1 := by
  have h := P.sliceEigenvalue_norm_one b values hb c r
  rw [P.regular_eigenvalue_law b values hb c r] at h
  simpa [ProjectingHalf.scaledRegularMatrix,
    Matrix.smul_apply, smul_eq_mul, norm_mul, norm_star] using h

/-- The scaled block entry is the conjugate of the corresponding slice
eigenvalue. -/
theorem ProjectingHalf.scaledRegularMatrix_entry_eq_star_eigenvalue
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    P.scaledRegularMatrix b c r = star (values c r) := by
  rw [P.regular_eigenvalue_law b values hb c r]
  simp [ProjectingHalf.scaledRegularMatrix, Matrix.smul_apply,
    smul_eq_mul, star_mul, P.scale_real]
  ring

/-- The scaled regular matrix of a common eigenbasis satisfies `Mᴴ M = q`. -/
theorem ProjectingHalf.scaledRegularMatrix_hadamard_left
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r) :
    (P.scaledRegularMatrix b).conjTranspose *
      P.scaledRegularMatrix b =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  unfold ProjectingHalf.scaledRegularMatrix
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [P.regularBasisMatrix_unitary_left b values hb]
  rw [smul_smul, P.scale_real]
  simpa [pow_two] using congrArg
    (fun z : ℂ => z • (1 : Matrix (Fin q) (Fin q) ℂ)) P.scale_sq

/-- The scaled regular matrix of a common eigenbasis satisfies `M Mᴴ = q`. -/
theorem ProjectingHalf.scaledRegularMatrix_hadamard_right
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r) :
    P.scaledRegularMatrix b *
      (P.scaledRegularMatrix b).conjTranspose =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  have hright : regularBasisMatrix b *
      (regularBasisMatrix b).conjTranspose = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin q))).mp
      (P.regularBasisMatrix_unitary_left b values hb)
  unfold ProjectingHalf.scaledRegularMatrix
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [hright, smul_smul, P.scale_real]
  simpa [pow_two] using congrArg
    (fun z : ℂ => z • (1 : Matrix (Fin q) (Fin q) ℂ)) P.scale_sq

/-- Every entry of the scaled regular matrix has modulus one. -/
theorem ProjectingHalf.scaledRegularMatrix_entry_unit
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c r : Fin q) :
    P.scaledRegularMatrix b c r *
      star (P.scaledRegularMatrix b c r) = 1 := by
  have hn := P.scaledRegularMatrix_entry_norm_one b values hb c r
  have hns : Complex.normSq (P.scaledRegularMatrix b c r) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hn]
    norm_num
  have h := Complex.mul_conj (P.scaledRegularMatrix b c r)
  rw [hns] at h
  norm_num at h
  simpa only [Complex.star_def] using h

/-- Every column of the scaled regular matrix sums to the scale. -/
theorem ProjectingHalf.scaledRegularMatrix_column_sum
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (r : Fin q) :
    (∑ c : Fin q, P.scaledRegularMatrix b c r) = P.scale := by
  simp only [ProjectingHalf.scaledRegularMatrix,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, P.regularBasisMatrix_column_sum b values hb r]
  ring

/-- Every row of the scaled regular matrix sums to the scale. -/
theorem ProjectingHalf.scaledRegularMatrix_row_sum
    (P : ProjectingHalf q)
    (b : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)))
    (values : Fin q → Fin q → ℂ)
    (hb : ∀ c r, P.sliceLin c (b r) = values c r • b r)
    (c : Fin q) :
    (∑ r : Fin q, P.scaledRegularMatrix b c r) = P.scale := by
  simp only [ProjectingHalf.scaledRegularMatrix,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, P.regularBasisMatrix_row_sum b values hb c]
  ring

/-- The regular bipartite block and its link to the triangle basis. -/
theorem ProjectingHalf.exists_regular_block
    (P : ProjectingHalf q) :
    ∃ G F : Matrix (Fin q) (Fin q) ℂ,
      F = P.scale • G ∧
      G.conjTranspose * G = 1 ∧
      (∀ r : Fin q, (∑ c : Fin q, G c r) = 1) ∧
      (∀ c : Fin q, (∑ r : Fin q, G c r) = 1) ∧
      TriangleLaw P.H G ∧
      F.conjTranspose * F =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      F * F.conjTranspose =
        (q : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) ∧
      (∀ c r : Fin q, F c r * star (F c r) = 1) ∧
      (∀ r : Fin q, (∑ c : Fin q, F c r) = P.scale) ∧
      (∀ c : Fin q, (∑ r : Fin q, F c r) = P.scale) := by
  obtain ⟨b, values, hb⟩ := P.exists_sliceOrthonormalBasis
  exact ⟨regularBasisMatrix b, P.scaledRegularMatrix b, rfl,
    P.regularBasisMatrix_unitary_left b values hb,
    P.regularBasisMatrix_column_sum b values hb,
    P.regularBasisMatrix_row_sum b values hb,
    P.triangleLaw_of_sliceEigenbasis b values hb,
    P.scaledRegularMatrix_hadamard_left b values hb,
    P.scaledRegularMatrix_hadamard_right b values hb,
    P.scaledRegularMatrix_entry_unit b values hb,
    P.scaledRegularMatrix_column_sum b values hb,
    P.scaledRegularMatrix_row_sum b values hb⟩

end SymPlGH.ProjectingSpider
