module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraChartL
public import SymPlGH.Core.DoubleHadamardChargedBlockLaws

@[expose] public section

attribute [local simp] Function.swap

/-!
# The algebra `N' = F(A_R)` inside `W Wᵛ` and `Wᵛ W` at a support pair (Section 44)

Theorem 44.3 (the chart: `π_R^(s)(y) = U_s diag(y) U_s^*`, `U_1 = U`, `U_(-1) = conj U`; for
the right positions `z^R_j` the left actions of
the central projections `q_j` of `N'`; a left position has the expectation `1 / h_L` on `N'`, Lemma 15.16), Section 44
(the change between the realizations); Lemma 15.16; Theorem 15.11 (the blocks into the point are the outer class
projections).

The image of `A_R` in `End V = V ⊗ Vᵛ` is the range of `(U ⊗ Ū) Δ` (`y ↦ U diag(y) U^*`), and in `Vᵛ ⊗ V` the range of
`(Ū ⊗ U) Δ`, with `U` the normalized source of the core. Both are taken here as natural maps of carriers, the named
hypotheses `hjW`, `hjD` (the copies `A_R → V_R ⊗ Vᵛ_R` followed by the sources `H`, `H̄`, rescaled); the laws are those
of `AlgebraChartL` conjugated by `U ⊗ Ū`:

* matrix lemmas: `reassocKron_conj` (`(1 ⊗ U) G' (1 ⊗ U^*)` reassociated is `G'` reassociated conjugated by
  `1 ⊗ (U ⊗ W)`), `reassocKron_comm_conj`, `reassocKron_exp_conj`; `conj_sum_kron_offDiag`, `conj_sum_kron_diag`;
* `ShoreMatrices.srcU` and its unitarity; the blocks in the coordinates of `U`: for a right position the blocks into
  its point on `V` are `U P_x U^*` with `P_x` an outer class projection, on `Vᵛ` the transposes of `U D U^*` with `D`
  diagonal (Theorem 15.11); for a left position the transported blocks have the diagonal `|T| / q` (Section 15);
* `algRπW`, `algRπD`, `algRθ` with idempotence, adjoint, coevaluation, `θ θ^* = π_W`, `θ^* θ = π_D`, `θ` on the
  coevaluation, the middle cut by `z^R_j` commuting with `π` (`algRπW_mid`, `algRπD_mid`) and the expectation
  `|T| / q` of `z^L_l` (`algRπW_exp`, `algRπD_exp`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

section ConjMatrices

variable {I Y ι : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype ι]

/-- The matrix `1 ⊗ (U ⊗ W)` is `(1 ⊗ U) ⊗ W` reindexed by the associator. -/
theorem one_kron_kron_eq (U W : Matrix Y Y ℂ) :
    (1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W) =
      (((1 : Matrix I I ℂ) ⊗ₖ U) ⊗ₖ W).submatrix (Equiv.prodAssoc I Y Y).symm (Equiv.prodAssoc I Y Y).symm :=
  (kronecker_assoc' _ _ _).symm

/-- **A conjugation of the first factor read on the reassociated product**:
`(1 ⊗ U) G' (1 ⊗ U^*)` reassociated is `(1 ⊗ (U ⊗ W)) (G' reassociated) (1 ⊗ (U ⊗ W))^*` when `W W^* = 1`. -/
theorem reassocKron_conj (G' : Matrix (I × Y) (I × Y) ℂ) (U W : Matrix Y Y ℂ) (hW : W * Wᴴ = 1) :
    reassocKron (((1 : Matrix I I ℂ) ⊗ₖ U) * G' * ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ)) =
      ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W)) * reassocKron G' * ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W))ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, one_kron_kron_eq, one_kron_kron_eq,
    reassocKron, reassocKron, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, hW]

/-- `1 ⊗ₖ (A P Aᴴ)` is the conjugate of `1 ⊗ₖ P` by `1 ⊗ₖ A`. -/
theorem one_kron_conj (A P : Matrix (Y × Y) (Y × Y) ℂ) :
    (1 : Matrix I I ℂ) ⊗ₖ (A * P * Aᴴ) =
      ((1 : Matrix I I ℂ) ⊗ₖ A) * ((1 : Matrix I I ℂ) ⊗ₖ P) * ((1 : Matrix I I ℂ) ⊗ₖ A)ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]

/-- For isometries `U` and `W`, `1 ⊗ (U ⊗ W)` is an isometry. -/
theorem one_kron_kron_isometry (U W : Matrix Y Y ℂ) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W))ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, hU, hW, Matrix.one_mul, one_kronecker_one, one_kronecker_one]

/-- For a coisometry `U`, conjugating `G` by `1 ⊗ Uᴴ` and back recovers `G`. -/
theorem conj_unconj (G : Matrix (I × Y) (I × Y) ℂ) (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) :
    G = ((1 : Matrix I I ℂ) ⊗ₖ U) * (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) *
      ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) := by
  have h1 : ((1 : Matrix I I ℂ) ⊗ₖ U) * ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hU', one_kronecker_one]
  calc G = (((1 : Matrix I I ℂ) ⊗ₖ U) * ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ)) * G *
        (((1 : Matrix I I ℂ) ⊗ₖ U) * ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ)) := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Conjugation by an isometry preserves commutation. -/
theorem conj_comm_of_comm {n : Type} [Fintype n] [DecidableEq n] (K P R : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (hc : P * R = R * P) : (K * P * Kᴴ) * (K * R * Kᴴ) = (K * R * Kᴴ) * (K * P * Kᴴ) := by
  calc (K * P * Kᴴ) * (K * R * Kᴴ) = K * P * (Kᴴ * K) * R * Kᴴ := by simp only [Matrix.mul_assoc]
    _ = K * (P * R) * Kᴴ := by rw [hK, Matrix.mul_one, Matrix.mul_assoc K P R]
    _ = K * (R * P) * Kᴴ := by rw [hc]
    _ = K * R * (Kᴴ * K) * P * Kᴴ := by rw [hK, Matrix.mul_one, Matrix.mul_assoc K R P]
    _ = (K * R * Kᴴ) * (K * P * Kᴴ) := by simp only [Matrix.mul_assoc]

/-- The relation `P R P = c P` is preserved by conjugation by an isometry. -/
theorem conj_exp_of_exp {n : Type} [Fintype n] [DecidableEq n] (K P R : Matrix n n ℂ) (hK : Kᴴ * K = 1)
    (c : ℂ) (he : P * R * P = c • P) : (K * P * Kᴴ) * (K * R * Kᴴ) * (K * P * Kᴴ) = c • (K * P * Kᴴ) := by
  calc (K * P * Kᴴ) * (K * R * Kᴴ) * (K * P * Kᴴ) = K * P * (Kᴴ * K) * R * (Kᴴ * K) * P * Kᴴ := by
        simp only [Matrix.mul_assoc]
    _ = K * (P * R * P) * Kᴴ := by rw [hK, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = c • (K * P * Kᴴ) := by rw [he, Matrix.mul_smul, Matrix.smul_mul]

/-- **A right action diagonal in the coordinates `U` commutes with the conjugated pair projection.** -/
theorem reassocKron_comm_conj (G : Matrix (I × Y) (I × Y) ℂ) (U W : Matrix Y Y ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1)
    (hG : ∀ i y i' y', y ≠ y' →
      (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) (i, y) (i', y') = 0) :
    ((1 : Matrix I I ℂ) ⊗ₖ ((U ⊗ₖ W) * pairProjection (C := Y) * (U ⊗ₖ W)ᴴ)) * reassocKron G =
      reassocKron G * ((1 : Matrix I I ℂ) ⊗ₖ ((U ⊗ₖ W) * pairProjection (C := Y) * (U ⊗ₖ W)ᴴ)) := by
  have hc := reassocKron_comm_pair _ hG
  have hR : reassocKron G = ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W)) *
      reassocKron (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) *
      ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W))ᴴ := by
    rw [← reassocKron_conj _ U W hW', ← conj_unconj G U hU']
  rw [hR, one_kron_conj]
  exact conj_comm_of_comm _ _ _ (one_kron_kron_isometry U W hU hW) hc

/-- **A right action of constant diagonal in the coordinates `U` has a constant expectation on the conjugated pair
projection.** -/
theorem reassocKron_exp_conj (G : Matrix (I × Y) (I × Y) ℂ) (U W : Matrix Y Y ℂ) (hU : Uᴴ * U = 1)
    (hU' : U * Uᴴ = 1) (hW : Wᴴ * W = 1) (hW' : W * Wᴴ = 1) (c : ℂ)
    (hG : ∀ i i' y,
      (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) (i, y) (i', y) = if i = i' then c else 0) :
    ((1 : Matrix I I ℂ) ⊗ₖ ((U ⊗ₖ W) * pairProjection (C := Y) * (U ⊗ₖ W)ᴴ)) * reassocKron G *
        ((1 : Matrix I I ℂ) ⊗ₖ ((U ⊗ₖ W) * pairProjection (C := Y) * (U ⊗ₖ W)ᴴ)) =
      c • ((1 : Matrix I I ℂ) ⊗ₖ ((U ⊗ₖ W) * pairProjection (C := Y) * (U ⊗ₖ W)ᴴ)) := by
  have he := reassocKron_exp_pair _ c hG
  have hR : reassocKron G = ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W)) *
      reassocKron (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) *
      ((1 : Matrix I I ℂ) ⊗ₖ (U ⊗ₖ W))ᴴ := by
    rw [← reassocKron_conj _ U W hW', ← conj_unconj G U hU']
  rw [hR, one_kron_conj]
  exact conj_exp_of_exp _ _ _ (one_kron_kron_isometry U W hU hW) c he

/-- Conjugating a sum of Kronecker products by `1 ⊗ U` conjugates the second factors. -/
theorem one_kron_conj_sum_kron (U : Matrix Y Y ℂ) (A : ι → Matrix I I ℂ) (B : ι → Matrix Y Y ℂ) :
    ((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * (∑ x, A x ⊗ₖ (B x)ᴴ) * ((1 : Matrix I I ℂ) ⊗ₖ U) =
      ∑ x, A x ⊗ₖ (Uᴴ * B x * U)ᴴ := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The conjugated sum of Kronecker products vanishes off the diagonal of the second coordinate
    when the conjugated second factors are diagonal. -/
theorem conj_sum_kron_offDiag (G : Matrix (I × Y) (I × Y) ℂ) (U : Matrix Y Y ℂ) (A : ι → Matrix I I ℂ)
    (B : ι → Matrix Y Y ℂ) (hG : G = ∑ x, A x ⊗ₖ (B x)ᴴ) (hB : ∀ x a b, a ≠ b → (Uᴴ * B x * U) a b = 0)
    (i : I) (y : Y) (i' : I) (y' : Y) (h : y ≠ y') :
    (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) (i, y) (i', y') = 0 := by
  subst hG
  rw [one_kron_conj_sum_kron]
  exact sum_kron_adj_offDiag _ _ hB i y i' y' h

/-- On the diagonal of the second coordinate, the conjugated sum of Kronecker products is `star c`
    times the Kronecker delta of the first coordinates. -/
theorem conj_sum_kron_diag (G : Matrix (I × Y) (I × Y) ℂ) (U : Matrix Y Y ℂ) (A : ι → Matrix I I ℂ)
    (B : ι → Matrix Y Y ℂ) (hG : G = ∑ x, A x ⊗ₖ (B x)ᴴ) (c : ℂ) (hB : ∀ x y, (Uᴴ * B x * U) y y = c)
    (hA : ∑ x, A x = 1) (i i' : I) (y : Y) :
    (((1 : Matrix I I ℂ) ⊗ₖ Uᴴ) * G * ((1 : Matrix I I ℂ) ⊗ₖ U)) (i, y) (i', y) = if i = i' then star c else 0 := by
  subst hG
  rw [one_kron_conj_sum_kron]
  exact sum_kron_adj_diag _ _ c hB hA i i' y

/-- `(U ⊗ Ū) Δ` is an isometry for a unitary `U`. -/
theorem kron_copy_isometry (U W : Matrix Y Y ℂ) (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1) :
    ((U ⊗ₖ W) * coordinateCopy (C := Y))ᴴ * ((U ⊗ₖ W) * coordinateCopy (C := Y)) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((U ⊗ₖ W)ᴴ), conjTranspose_kronecker,
    ← mul_kronecker_mul, hU, hW, one_kronecker_one, Matrix.one_mul, coordinateCopy_isometry]

/-- `(U ⊗ Ū) Δ` carries the ones to the cup `Σ_a e_a ⊗ e_a`. -/
theorem kron_star_copy_ones (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) :
    (U ⊗ₖ U.map star) * coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ =
      coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ := by
  ext ⟨i, j⟩ ⟨⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, copy_mul_onesRowAdj]
  simp only [copy_mul_onesRowAdj, kroneckerMap_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h := congrFun (congrFun hU' i) j
  rw [Matrix.mul_apply] at h
  simp only [conjTranspose_apply] at h
  rw [h, Matrix.one_apply]

/-- `(Ū ⊗ U) Δ` carries the ones to the cup. -/
theorem star_kron_copy_ones (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) :
    (U.map star ⊗ₖ U) * coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ =
      coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ := by
  ext ⟨i, j⟩ ⟨⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, copy_mul_onesRowAdj]
  simp only [copy_mul_onesRowAdj, kroneckerMap_apply, Matrix.map_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h := congrFun (congrFun hU' j) i
  rw [Matrix.mul_apply] at h
  simp only [conjTranspose_apply] at h
  rw [show (∑ x, star (U i x) * U j x) = ∑ x, U j x * star (U i x) from
    Finset.sum_congr rfl fun x _ => mul_comm _ _, h, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The conjugate transpose of the entrywise conjugate is the transpose. -/
theorem map_star_conjTranspose_eq (U : Matrix Y Y ℂ) : (U.map star)ᴴ = Uᵀ := by
  ext a b
  simp [conjTranspose_apply]

/-- The entrywise conjugate of a matrix is the transpose of its adjoint. -/
theorem map_star_eq_transpose (U : Matrix Y Y ℂ) : U.map star = (Uᴴ)ᵀ := by
  ext a b
  simp [conjTranspose_apply]

/-- The entrywise conjugate of an isometry is an isometry. -/
theorem map_star_conjTranspose_mul (U : Matrix Y Y ℂ) (hU : Uᴴ * U = 1) : (U.map star)ᴴ * U.map star = 1 := by
  rw [map_star_conjTranspose_eq, map_star_eq_transpose, ← transpose_mul, hU, transpose_one]

/-- The entrywise conjugate of a coisometry is a coisometry. -/
theorem map_star_mul_conjTranspose (U : Matrix Y Y ℂ) (hU' : U * Uᴴ = 1) : U.map star * (U.map star)ᴴ = 1 := by
  rw [map_star_conjTranspose_eq, map_star_eq_transpose, ← transpose_mul, hU', transpose_one]

/-- For an isometry `J`, the range projection `J Jᴴ` fixes `J v`. -/
theorem isometry_proj_fix {m n o : Type} [Fintype m] [Fintype n] [DecidableEq n] (J : Matrix m n ℂ)
    (hJ : Jᴴ * J = 1) (v : Matrix n o ℂ) : J * Jᴴ * (J * v) = J * v := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul]

/-- For an isometry `J`, the range projection `J Jᴴ` is idempotent. -/
theorem isometry_proj_idem {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (J : Matrix m n ℂ)
    (hJ : Jᴴ * J = 1) : J * Jᴴ * (J * Jᴴ) = J * Jᴴ :=
  isometry_proj_fix J hJ Jᴴ

/-- The range projection `J Jᴴ` is self-adjoint. -/
theorem isometry_proj_adj {m n : Type} [Fintype n] (J : Matrix m n ℂ) : (J * Jᴴ)ᴴ = J * Jᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

/-- The entrywise conjugate of a matrix is the adjoint of its transpose. -/
theorem map_star_eq_conjTranspose_transpose (U : Matrix Y Y ℂ) : U.map star = (Uᵀ)ᴴ := by
  ext a b
  simp [conjTranspose_apply]

/-- The transpose of a conjugate `U Pm Uᴴ` is the conjugate of `Pmᵀ` by the entrywise conjugate of
    `U`. -/
theorem transpose_conj_eq (U Pm : Matrix Y Y ℂ) :
    (U * Pm * Uᴴ)ᵀ = U.map star * Pmᵀ * (U.map star)ᴴ := by
  rw [transpose_mul, transpose_mul, map_star_conjTranspose_eq, ← map_star_eq_transpose, Matrix.mul_assoc]

/-- For an isometry `W`, compressing `W Pm Wᴴ` by `W` recovers `Pm`. -/
theorem unconj_unconj (W Pm : Matrix Y Y ℂ) (hW : Wᴴ * W = 1) : Wᴴ * (W * Pm * Wᴴ) * W = Pm := by
  simp only [← Matrix.mul_assoc]
  rw [hW, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one]

/-- For an isometry `J1`, the change of chart `J2 J1ᴴ` sends `J1 v` to `J2 v`. -/
theorem chg_fix {m n o : Type} [Fintype m] [Fintype n] [DecidableEq n] (J1 J2 : Matrix m n ℂ)
    (hJ1 : J1ᴴ * J1 = 1) (v : Matrix n o ℂ) : J2 * J1ᴴ * (J1 * v) = J2 * v := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc J1ᴴ, hJ1, Matrix.one_mul]

/-- For an isometry `J2`, the change of chart `J2 J1ᴴ` has initial projection `J1 J1ᴴ`. -/
theorem chg_adj_chg {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (J1 J2 : Matrix m n ℂ)
    (hJ2 : J2ᴴ * J2 = 1) : (J2 * J1ᴴ)ᴴ * (J2 * J1ᴴ) = J1 * J1ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc J2ᴴ, hJ2,
    Matrix.one_mul]

/-- For an isometry `J1`, the change of chart `J2 J1ᴴ` has final projection `J2 J2ᴴ`. -/
theorem chg_chg_adj {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (J1 J2 : Matrix m n ℂ)
    (hJ1 : J1ᴴ * J1 = 1) : (J2 * J1ᴴ) * (J2 * J1ᴴ)ᴴ = J2 * J2ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc J1ᴴ, hJ1,
    Matrix.one_mul]

/-- The range projection of `A · copy` is `A` conjugating the pair projection. -/
theorem kron_copy_proj (A : Matrix (Y × Y) (Y × Y) ℂ) :
    A * coordinateCopy (C := Y) * (A * coordinateCopy (C := Y))ᴴ = A * pairProjection (C := Y) * Aᴴ := by
  rw [conjTranspose_mul, ← coordinateCopy_mul_adjoint]
  simp only [Matrix.mul_assoc]

end ConjMatrices

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The normalized source `U = H / √q` of the core. -/
abbrev srcU (D : FramedProductData P R₀) : Matrix (Fin q) (Fin q) ℂ :=
  MaskedDoubleHadamardForm.normalizedSource (core D.presentation)

include M in
/-- The source unitary is unitary. -/
theorem srcU_unitary : (srcU D)ᴴ * srcU D = 1 ∧ srcU D * (srcU D)ᴴ = 1 := by
  have : Nonempty (Fin q) := ⟨(Classical.arbitrary pair.rightSupport).1⟩
  exact normalizedHadamard_unitary _ M.hadamard

include M in
/-- The conjugate source unitary is unitary. -/
theorem srcUbar_unitary : ((srcU D).map star)ᴴ * (srcU D).map star = 1 ∧
    (srcU D).map star * ((srcU D).map star)ᴴ = 1 :=
  ⟨map_star_conjTranspose_mul _ (M.srcU_unitary).1, map_star_mul_conjTranspose _ (M.srcU_unitary).2⟩

include M in
/-- **The blocks of `O_R` into its point are the outer class projections** (Theorem 15.11, in the S-form of the right
chart). -/
theorem rightChart_in_point (x : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) :
    passageBlock charts.right.chargedPassage charts.right.referenceClass x =
      (SForm.outerProj x).submatrix charts.right.column charts.right.column := by
  have h := charts.rightForm.passageBlock_chargedPassage_eq_Q M.hadamard x charts.right.referenceClass
  rw [SForm.Q_outPoint (charts.rightForm.gaugedSForm_gauged M.hadamard)] at h
  exact h

include M in
/-- The passage blocks of the right charged passage at the reference class are diagonal. -/
theorem rightChart_in_point_offDiag (x : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (a b : Fin q)
    (h : a ≠ b) : passageBlock charts.right.chargedPassage charts.right.referenceClass x a b = 0 := by
  rw [M.rightChart_in_point]
  simp only [Matrix.submatrix_apply, SForm.outerProj, Matrix.diagonal_apply]
  exact ite_eq_right_iff.mpr (fun e => absurd (charts.right.column.injective e) h)

/-- On `V`, in the coordinates `U`, the blocks of `O_R` into its point are diagonal (Section 44). -/
theorem conjU_L1_rightBlock_offDiag (x : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (a b : Fin q)
    (h : a ≠ b) :
    ((srcU D)ᴴ * passageBlock (M.L1.pass true) charts.right.referenceClass x * srcU D) a b = 0 := by
  obtain ⟨hU, -⟩ := M.srcU_unitary
  rw [M.L1_rightBlock, unconj_unconj _ _ hU]
  exact M.rightChart_in_point_offDiag x a b h

/-- On `V`, in the coordinates `U`, the blocks of `O_L` into its point have the diagonal `|T| / q`
(Theorem 15.11 on the left shore). -/
theorem conjU_L1_leftBlock_diag (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (y : Fin q) :
    ((srcU D)ᴴ * passageBlock (M.L1.pass false) charts.left.referenceClass x * srcU D) y y =
      (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  rw [M.L1_leftBlock]
  exact M.left_transported_diag x charts.left.referenceClass y

/-- On `Vᵛ`, in the coordinates `Ū`, the blocks of `O_R` into its point are diagonal: they are the transposes of
`U D U^*` with `D` a block of the charged passage out of the point (Theorem 15.11). -/
theorem conjUbar_Lv_rightBlock_offDiag (x : Fin (Fintype.card (Fin q) / pair.rightSupport.card)) (a b : Fin q)
    (h : a ≠ b) :
    (((srcU D).map star)ᴴ * passageBlock (M.Lv.pass true) charts.right.referenceClass x * (srcU D).map star) a b =
      0 := by
  obtain ⟨hUb, -⟩ := M.srcUbar_unitary
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨-, -, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  have e : passageBlock (M.Lv.pass true) charts.right.referenceClass x =
      (srcU D * passageBlock charts.right.chargedPassage x charts.right.referenceClass * (srcU D)ᴴ)ᵀ := by
    rw [M.Lv_true]
    refine (passageBlock_mate_grade hN lawsPL hN charts.right.referenceClass x).trans ?_
    rw [lawsPL.power_one, transportCodePassage_block]
  rw [e, transpose_conj_eq, unconj_unconj _ _ hUb, Matrix.transpose_apply]
  exact entR.pointBlock_offDiag x (Ne.symm h)

/-- On `Vᵛ`, in the coordinates `Ū`, the blocks of `O_L` into its point have the diagonal `|T| / q` (Theorem 15.11
on the left shore, through the source `Uᵀ` of the left chart). -/
theorem conjUbar_Lv_leftBlock_diag (x : Fin (Fintype.card (Fin q) / pair.leftSupport.card)) (y : Fin q) :
    (((srcU D).map star)ᴴ * passageBlock (M.Lv.pass false) charts.left.referenceClass x * (srcU D).map star) y y =
      (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  obtain ⟨-, lawsQL, -, lawsQR⟩ := pair.outerChargedPassage_dualLaws C finite charts
  have hN : 1 ≤ period := C.entryPositive
  have hmod : ((period - 1) * (period - 1)) % period = 1 % period := by
    obtain ⟨t, rfl⟩ : ∃ t, period = t + 1 := ⟨period - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : t * t = (t - 1) * (t + 1) + 1 ∨ t = 0 := by
      rcases t with _ | t
      · right; rfl
      · left; simp only [Nat.add_sub_cancel]; ring
    rcases this with h | h
    · rw [h, Nat.mul_comm (t - 1), Nat.mul_add_mod]
    · subst h; simp
  have hU : MaskedDoubleHadamardForm.normalizedSource (core D.presentation)ᵀ =
      (MaskedDoubleHadamardForm.normalizedSource (core D.presentation))ᵀ := by
    unfold MaskedDoubleHadamardForm.normalizedSource
    rw [Matrix.transpose_smul]
  have h := MaskedDoubleHadamardForm.transportedBlock_diag charts.leftForm M.hadamard.transpose
    charts.left.referenceClass x y
  rw [lawsQR.power_one, transportCodePassage_block, hU] at h
  have eB : passageBlock (M.Lv.pass false) charts.left.referenceClass x =
      passageBlock charts.left.chargedPassage charts.left.referenceClass x := by
    rw [M.Lv_false, lawsQL.power_mod hmod, lawsQL.power_one]
    rfl
  rw [eB, map_star_conjTranspose_eq, map_star_eq_conjTranspose_transpose]
  exact h.trans (by rw [Fintype.card_fin])

/-- The scalar `|S_L| / q` is real. -/
theorem star_leftScale : star ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) =
    (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ := by
  simp

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)

/-! ### The right actions of the positions in the coordinates `U`, `Ū` -/

/-- The conjugated reading of a right position on `W` is diagonal in the second coordinate. -/
theorem conjRightW_rightPos_offDiag (j : Fin (M.outerFamily.slotCount O.sort true)) (i i' : Fin r) (y y' : Fin q)
    (h : y ≠ y') :
    (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (srcU D)ᴴ) *
        (show Matrix (Fin r × Fin q) (Fin r × Fin q) ℂ from (carrierData O.res M.L1 hV hp pL1).rightW
          (O.position (s := true) charts.right.referenceClass (M.outerFamily.slotAt O.sort true j) :
            Matrix (Fin O.k) (Fin O.k) ℂ)) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ srcU D)) (i, y) (i', y') = 0 :=
  conj_sum_kron_offDiag _ _ _ _ (O.rightW_position M.L1 hV hp pL1 M.outerPoint true j)
    (fun x a b hab => M.conjU_L1_rightBlock_offDiag x a b hab) i y i' y' h

/-- On the diagonal of the second coordinate, the conjugated reading of a left position on `W` is
    `|S_L| / q` times the Kronecker delta. -/
theorem conjRightW_leftPos_diag (l : Fin (M.outerFamily.slotCount O.sort false)) (i i' : Fin r) (y : Fin q) :
    (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (srcU D)ᴴ) *
        (show Matrix (Fin r × Fin q) (Fin r × Fin q) ℂ from (carrierData O.res M.L1 hV hp pL1).rightW
          (O.position (s := false) charts.left.referenceClass (M.outerFamily.slotAt O.sort false l) :
            Matrix (Fin O.k) (Fin O.k) ℂ)) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ srcU D)) (i, y) (i', y) =
      if i = i' then (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ else 0 := by
  refine (conj_sum_kron_diag _ _ _ _ (O.rightW_position M.L1 hV hp pL1 M.outerPoint false l) _
    (fun x y => M.conjU_L1_leftBlock_diag x y)
    (O.sum_corner_rightMulM hV false _ (M.outerFamily.sort_slotAt (sort := O.sort) false l)) i i' y).trans ?_
  rw [star_leftScale]

/-- The conjugated reading of a right position on `Wᵛ` is diagonal in the second coordinate. -/
theorem conjRightWv_rightPos_offDiag (j : Fin (M.outerFamily.slotCount O.sort true)) (i i' : Fin r)
    (y y' : Fin q) (h : y ≠ y') :
    (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ((srcU D).map star)ᴴ) *
        (show Matrix (Fin r × Fin q) (Fin r × Fin q) ℂ from (carrierData O.res M.Lv hV hp pLv).rightW
          (O.position (s := true) charts.right.referenceClass (M.outerFamily.slotAt O.sort true j) :
            Matrix (Fin O.k) (Fin O.k) ℂ)) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (srcU D).map star)) (i, y) (i', y') = 0 :=
  conj_sum_kron_offDiag _ _ _ _ (O.rightW_position M.Lv hV hp pLv M.outerPoint true j)
    (fun x a b hab => M.conjUbar_Lv_rightBlock_offDiag x a b hab) i y i' y' h

/-- On the diagonal of the second coordinate, the conjugated reading of a left position on `Wᵛ` is
    `|S_L| / q` times the Kronecker delta. -/
theorem conjRightWv_leftPos_diag (l : Fin (M.outerFamily.slotCount O.sort false)) (i i' : Fin r) (y : Fin q) :
    (((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ((srcU D).map star)ᴴ) *
        (show Matrix (Fin r × Fin q) (Fin r × Fin q) ℂ from (carrierData O.res M.Lv hV hp pLv).rightW
          (O.position (s := false) charts.left.referenceClass (M.outerFamily.slotAt O.sort false l) :
            Matrix (Fin O.k) (Fin O.k) ℂ)) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (srcU D).map star)) (i, y) (i', y) =
      if i = i' then (pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹ else 0 := by
  refine (conj_sum_kron_diag _ _ _ _ (O.rightW_position M.Lv hV hp pLv M.outerPoint false l) _
    (fun x y => M.conjUbar_Lv_leftBlock_diag x y)
    (O.sum_corner_rightMulM hV false _ (M.outerFamily.sort_slotAt (sort := O.sort) false l)) i i' y).trans ?_
  rw [star_leftScale]

/-! ### The image of `A_R` -/

variable (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))
  (hjD : Carrier.Hom M.AR (M.Lv.tensor M.L1) (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)))

include M in
/-- The chart on `W Wᵛ` is an isometry. -/
theorem chartW_isometry : ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q))ᴴ *
    ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)) = 1 :=
  kron_copy_isometry _ _ M.srcU_unitary.1 M.srcUbar_unitary.1

include M in
/-- The chart on `Wᵛ W` is an isometry. -/
theorem chartD_isometry : (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q))ᴴ *
    (((srcU D).map star ⊗ₖ srcU D) * coordinateCopy (C := Fin q)) = 1 :=
  kron_copy_isometry _ _ M.srcUbar_unitary.1 M.srcU_unitary.1

/-- The projection of `F(V ⊗ Vᵛ)` onto the image of `A_R`: the opening of `(U ⊗ Ū) Δ Δ^* (U ⊗ Ū)^*`. -/
abbrev projBW : M.objLv O hV hp pL1 pLv ⟶ M.objLv O hV hp pL1 pLv :=
  carrierHom O.res hV hp (hjW.adjoint.comp hjW) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
    (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)

/-- The projection of `F(Vᵛ ⊗ V)` onto the image of `A_R`: the opening of `(Ū ⊗ U) Δ Δ^* (Ū ⊗ U)^*`. -/
abbrev projBD : M.objvL O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv :=
  carrierHom O.res hV hp (hjD.adjoint.comp hjD) (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
    (passesCarrier_tensor O.res hV hp _ _ pLv pL1)

/-- The change of the image of `A_R` from `F(V ⊗ Vᵛ)` to `F(Vᵛ ⊗ V)`. -/
abbrev chgB : M.objLv O hV hp pL1 pLv ⟶ M.objvL O hV hp pL1 pLv :=
  carrierHom O.res hV hp (hjW.adjoint.comp hjD) (passesCarrier_tensor O.res hV hp _ _ pL1 pLv)
    (passesCarrier_tensor O.res hV hp _ _ pLv pL1)

/-- The projection `projBW` is idempotent. -/
theorem projBW_idem : M.projBW O hV hp pL1 pLv hjW ≫ M.projBW O hV hp pL1 pLv hjW = M.projBW O hV hp pL1 pLv hjW := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ (isometry_proj_idem _ M.chartW_isometry) _ _

/-- The projection `projBD` is idempotent. -/
theorem projBD_idem : M.projBD O hV hp pL1 pLv hjD ≫ M.projBD O hV hp pL1 pLv hjD = M.projBD O hV hp pL1 pLv hjD := by
  rw [carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ (isometry_proj_idem _ M.chartD_isometry) _ _

/-- The projection `projBW` is self-adjoint. -/
theorem adj_projBW : Chains.BimCat.adj (M.projBW O hV hp pL1 pLv hjW) = M.projBW O hV hp pL1 pLv hjW :=
  (adj_carrierHom O.res hV hp _ _ _).trans (carrierHom_congr _ _ _ _ _ (isometry_proj_adj _) _ _)

/-- The projection `projBD` is self-adjoint. -/
theorem adj_projBD : Chains.BimCat.adj (M.projBD O hV hp pL1 pLv hjD) = M.projBD O hV hp pL1 pLv hjD :=
  (adj_carrierHom O.res hV hp _ _ _).trans (carrierHom_congr _ _ _ _ _ (isometry_proj_adj _) _ _)

/-- The opened cup is fixed by the projection onto `N'` in `W Wᵛ`. -/
theorem cup_projBW :
    carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) ≫ M.projBW O hV hp pL1 pLv hjW =
      carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [← kron_star_copy_ones (srcU D) M.srcU_unitary.2]
  exact isometry_proj_fix _ M.chartW_isometry _

/-- The opened adjoint cap is fixed by the projection onto `N'` in `Wᵛ W`. -/
theorem capAdj_projBD :
    carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) ≫ M.projBD O hV hp pL1 pLv hjD =
      carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copy_cap_adj, ← star_kron_copy_ones (srcU D) M.srcU_unitary.2]
  exact isometry_proj_fix _ M.chartD_isometry _

/-- The change of chart `chgB` is a partial isometry with initial projection `projBW`. -/
theorem chgB_adj : M.chgB O hV hp pL1 pLv hjW hjD ≫ Chains.BimCat.adj (M.chgB O hV hp pL1 pLv hjW hjD) =
    M.projBW O hV hp pL1 pLv hjW := by
  rw [show Chains.BimCat.adj (M.chgB O hV hp pL1 pLv hjW hjD) = carrierHom O.res hV hp
      (hjW.adjoint.comp hjD).adjoint (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) from adj_carrierHom O.res hV hp _ _ _, carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ (chg_adj_chg _ _ M.chartD_isometry) _ _

/-- The change of chart `chgB` is a partial isometry with final projection `projBD`. -/
theorem adj_chgB : Chains.BimCat.adj (M.chgB O hV hp pL1 pLv hjW hjD) ≫ M.chgB O hV hp pL1 pLv hjW hjD =
    M.projBD O hV hp pL1 pLv hjD := by
  rw [show Chains.BimCat.adj (M.chgB O hV hp pL1 pLv hjW hjD) = carrierHom O.res hV hp
      (hjW.adjoint.comp hjD).adjoint (passesCarrier_tensor O.res hV hp _ _ pLv pL1)
      (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) from adj_carrierHom O.res hV hp _ _ _, carrierHom_comp]
  exact carrierHom_congr _ _ _ _ _ (chg_chg_adj _ _ M.chartW_isometry) _ _

/-- The change of chart `chgB` carries the cup of `W Wᵛ` to the adjoint cap of `Wᵛ W`. -/
theorem cup_chgB :
    carrierHom O.res hV hp M.cup_hom (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pL1 pLv) ≫ M.chgB O hV hp pL1 pLv hjW hjD =
      carrierHom O.res hV hp M.cap_hom.adjoint (passesCarrier_unitC O.res hV hp)
        (passesCarrier_tensor O.res hV hp _ _ pLv pL1) := by
  rw [carrierHom_comp]
  refine carrierHom_congr _ _ _ _ _ ?_ _ _
  rw [copy_cap_adj]
  conv_lhs => rw [← kron_star_copy_ones (srcU D) M.srcU_unitary.2]
  rw [chg_fix _ _ M.chartW_isometry, star_kron_copy_ones (srcU D) M.srcU_unitary.2]

/-! ### The projections `π`, the change `θ` and their laws -/

/-- **The projection of `W Wᵛ` onto the image of `N' = F(A_R)`**. -/
abbrev algRπW : M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⟶
    M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) :=
  Chains.BimCat.conjBy (M.endL O hV hp pL1 pLv) (M.projBW O hV hp pL1 pLv hjW)

/-- **The projection of `Wᵛ W` onto the image of `N' = F(A_R)`**. -/
abbrev algRπD : Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 ⟶
    Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 :=
  Chains.BimCat.conjBy (M.endR O hV hp pL1 pLv) (M.projBD O hV hp pL1 pLv hjD)

/-- **The change of realization of `N'`** from `W Wᵛ` to `Wᵛ W` (Section 44). -/
def algRθ : M.objW O hV hp pL1 ⊗ Chains.BimCat.dualObj (M.objW O hV hp pL1) ⟶
    Chains.BimCat.dualObj (M.objW O hV hp pL1) ⊗ M.objW O hV hp pL1 :=
  M.endL O hV hp pL1 pLv ≫ M.chgB O hV hp pL1 pLv hjW hjD ≫ Chains.BimCat.adj (M.endR O hV hp pL1 pLv)

/-- The projection of `W Wᵛ` onto `N'` is idempotent. -/
theorem algRπW_idem : M.algRπW O hV hp pL1 pLv hjW ≫ M.algRπW O hV hp pL1 pLv hjW = M.algRπW O hV hp pL1 pLv hjW :=
  Chains.BimCat.conjBy_idem _ (M.endL_coiso O hV hp pL1 pLv) (M.projBW_idem O hV hp pL1 pLv hjW)

/-- The projection of `Wᵛ W` onto `N'` is idempotent. -/
theorem algRπD_idem : M.algRπD O hV hp pL1 pLv hjD ≫ M.algRπD O hV hp pL1 pLv hjD = M.algRπD O hV hp pL1 pLv hjD :=
  Chains.BimCat.conjBy_idem _ (M.endR_coiso O hV hp pL1 pLv) (M.projBD_idem O hV hp pL1 pLv hjD)

/-- The projection of `W Wᵛ` onto `N'` is self-adjoint. -/
theorem algRπW_adj : Chains.BimCat.adj (M.algRπW O hV hp pL1 pLv hjW) = M.algRπW O hV hp pL1 pLv hjW :=
  Chains.BimCat.conjBy_adj _ (M.adj_projBW O hV hp pL1 pLv hjW)

/-- The projection of `Wᵛ W` onto `N'` is self-adjoint. -/
theorem algRπD_adj : Chains.BimCat.adj (M.algRπD O hV hp pL1 pLv hjD) = M.algRπD O hV hp pL1 pLv hjD :=
  Chains.BimCat.conjBy_adj _ (M.adj_projBD O hV hp pL1 pLv hjD)

/-- The coevaluation of `W` lies in `N'`. -/
theorem algRπW_coev :
    (M.objW O hV hp pL1).dualCoev ≫ M.algRπW O hV hp pL1 pLv hjW = (M.objW O hV hp pL1).dualCoev :=
  Chains.BimCat.conjBy_fix _ (M.endL_iso O hV hp pL1 pLv) (M.dualCoev_endL O hV hp pL1 pLv)
    (by rw [Category.assoc, M.cup_projBW O hV hp pL1 pLv hjW])

/-- The adjoint evaluation of `W` lies in `N'`. -/
theorem algRπD_coev :
    Chains.BimCat.adj (M.objW O hV hp pL1).dualEv ≫ M.algRπD O hV hp pL1 pLv hjD =
      Chains.BimCat.adj (M.objW O hV hp pL1).dualEv :=
  Chains.BimCat.conjBy_fix _ (M.endR_iso O hV hp pL1 pLv) (M.adjDualEv_endR O hV hp pL1 pLv)
    (by rw [Category.assoc, M.capAdj_projBD O hV hp pL1 pLv hjD])

/-- The chart `θ` of `N'` has range projection the projection of `W Wᵛ`. -/
theorem algRθ_left : M.algRθ O hV hp pL1 pLv hjW hjD ≫ Chains.BimCat.adj (M.algRθ O hV hp pL1 pLv hjW hjD) =
    M.algRπW O hV hp pL1 pLv hjW := by
  unfold algRθ
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', Chains.BimCat.adj_adj_bim]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.endR O hV hp pL1 pLv)) (M.endR O hV hp pL1 pLv),
    M.endR_coiso O hV hp pL1 pLv, Category.id_comp, ← Category.assoc (M.chgB O hV hp pL1 pLv hjW hjD),
    M.chgB_adj O hV hp pL1 pLv hjW hjD]

/-- The chart `θ` of `N'` has source projection the projection of `Wᵛ W`. -/
theorem algRθ_right : Chains.BimCat.adj (M.algRθ O hV hp pL1 pLv hjW hjD) ≫ M.algRθ O hV hp pL1 pLv hjW hjD =
    M.algRπD O hV hp pL1 pLv hjD := by
  unfold algRθ
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', Chains.BimCat.adj_adj_bim]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj (M.endL O hV hp pL1 pLv)) (M.endL O hV hp pL1 pLv),
    M.endL_coiso O hV hp pL1 pLv, Category.id_comp,
    ← Category.assoc (Chains.BimCat.adj (M.chgB O hV hp pL1 pLv hjW hjD)), M.adj_chgB O hV hp pL1 pLv hjW hjD]

/-- The chart `θ` of `N'` carries the coevaluation to the adjoint evaluation. -/
theorem algRθ_coev :
    (M.objW O hV hp pL1).dualCoev ≫ M.algRθ O hV hp pL1 pLv hjW hjD =
      Chains.BimCat.adj (M.objW O hV hp pL1).dualEv := by
  unfold algRθ
  rw [← Category.assoc, M.dualCoev_endL O hV hp pL1 pLv, Category.assoc,
    ← Category.assoc (carrierHom _ _ _ _ _ _), M.cup_chgB O hV hp pL1 pLv hjW hjD, ← Category.assoc,
    ← M.adjDualEv_endR O hV hp pL1 pLv, Category.assoc, M.endR_iso O hV hp pL1 pLv, Category.comp_id]

/-! ### The left actions of the central projections for the right positions, and the expectations of the left
positions, on the image of `A_R` (Theorem 44.3, Lemma 15.16) -/

/-- The middle positions commute with the projection onto `N'` in `W Wᵛ`. -/
theorem midLv_projBW (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.midLv O hV hp pL1 pLv (M.rightPosS O hV j) ≫ M.projBW O hV hp pL1 pLv hjW =
      M.projBW O hV hp pL1 pLv hjW ≫ M.midLv O hV hp pL1 pLv (M.rightPosS O hV j) := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp _ (M.projBW O hV hp pL1 pLv hjW), Chains.BimCat.mat_comp (M.projBW O hV hp pL1 pLv hjW) _,
    OuterOpening.position_middle O M.L1 M.Lv hV hp pL1 pLv _ M.flipsR (M.outerFamily.slotAt O.sort true j),
    mat_carrierHom, kron_copy_proj]
  exact reassocKron_comm_conj _ _ _ M.srcU_unitary.1 M.srcU_unitary.2 M.srcUbar_unitary.1 M.srcUbar_unitary.2
    (fun i y i' y' h => M.conjRightW_rightPos_offDiag O hV hp pL1 j i i' y y' h)

/-- The middle positions commute with the projection onto `N'` in `Wᵛ W`. -/
theorem midvL_projBD (j : Fin (M.outerFamily.slotCount O.sort true)) :
    M.midvL O hV hp pL1 pLv (M.rightPosS O hV j) ≫ M.projBD O hV hp pL1 pLv hjD =
      M.projBD O hV hp pL1 pLv hjD ≫ M.midvL O hV hp pL1 pLv (M.rightPosS O hV j) := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp _ (M.projBD O hV hp pL1 pLv hjD), Chains.BimCat.mat_comp (M.projBD O hV hp pL1 pLv hjD) _,
    OuterOpening.position_middle O M.Lv M.L1 hV hp pLv pL1 _ M.flipsR (M.outerFamily.slotAt O.sort true j),
    mat_carrierHom, kron_copy_proj]
  exact reassocKron_comm_conj _ _ _ M.srcUbar_unitary.1 M.srcUbar_unitary.2 M.srcU_unitary.1 M.srcU_unitary.2
    (fun i y i' y' h => M.conjRightWv_rightPos_offDiag O hV hp pLv j i i' y y' h)

/-- Compressing the middle reading of a left position by `projBW` gives `|S_L| / q` times `projBW`. -/
theorem projBW_midLv_projBW (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.projBW O hV hp pL1 pLv hjW ≫ M.midLv O hV hp pL1 pLv (M.leftPosS O hV l) ≫ M.projBW O hV hp pL1 pLv hjW =
      ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) • M.projBW O hV hp pL1 pLv hjW := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp (M.projBW O hV hp pL1 pLv hjW) _, Chains.BimCat.mat_comp _ (M.projBW O hV hp pL1 pLv hjW),
    OuterOpening.position_middle O M.L1 M.Lv hV hp pL1 pLv _ M.flipsL (M.outerFamily.slotAt O.sort false l),
    Chains.BimCat.mat_smul, mat_carrierHom, kron_copy_proj]
  exact reassocKron_exp_conj _ _ _ M.srcU_unitary.1 M.srcU_unitary.2 M.srcUbar_unitary.1 M.srcUbar_unitary.2 _
    (fun i i' y => M.conjRightW_leftPos_diag O hV hp pL1 l i i' y)

/-- Compressing the middle reading of a left position by `projBD` gives `|S_L| / q` times `projBD`. -/
theorem projBD_midvL_projBD (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.projBD O hV hp pL1 pLv hjD ≫ M.midvL O hV hp pL1 pLv (M.leftPosS O hV l) ≫ M.projBD O hV hp pL1 pLv hjD =
      ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) • M.projBD O hV hp pL1 pLv hjD := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_comp (M.projBD O hV hp pL1 pLv hjD) _, Chains.BimCat.mat_comp _ (M.projBD O hV hp pL1 pLv hjD),
    OuterOpening.position_middle O M.Lv M.L1 hV hp pLv pL1 _ M.flipsL (M.outerFamily.slotAt O.sort false l),
    Chains.BimCat.mat_smul, mat_carrierHom, kron_copy_proj]
  exact reassocKron_exp_conj _ _ _ M.srcUbar_unitary.1 M.srcUbar_unitary.2 M.srcU_unitary.1 M.srcU_unitary.2 _
    (fun i i' y => M.conjRightWv_leftPos_diag O hV hp pLv l i i' y)

/-- **Middle cuts for `N'` on `W Wᵛ`** (Section 44): the middle cut by a right position commutes with `π`. -/
theorem algRπW_mid (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (unitRight (M.rightPosS O hV j) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algRπW O hV hp pL1 pLv hjW =
      M.algRπW O hV hp pL1 pLv hjW ≫
        (unitRight (M.rightPosS O hV j) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) :=
  Chains.BimCat.conjBy_comm _ (M.endL_iso O hV hp pL1 pLv) (M.endL_coiso O hV hp pL1 pLv)
    (endIsoL_mid ..) (M.midLv_projBW O hV hp pL1 pLv hjW j)

/-- **Middle cuts for `N'` on `Wᵛ W`** (Section 44). -/
theorem algRπD_mid (j : Fin (M.outerFamily.slotCount O.sort true)) :
    (unitRight (M.rightPosS O hV j) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algRπD O hV hp pL1 pLv hjD =
      M.algRπD O hV hp pL1 pLv hjD ≫
        (unitRight (M.rightPosS O hV j) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) :=
  Chains.BimCat.conjBy_comm _ (M.endR_iso O hV hp pL1 pLv) (M.endR_coiso O hV hp pL1 pLv)
    (endIsoR_mid ..) (M.midvL_projBD O hV hp pL1 pLv hjD j)

/-- **The expectation of a left position for `N'` on `W Wᵛ`** (Lemma 15.16): a left position has the expectation
`|T| / q`. -/
theorem algRπW_exp (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.algRπW O hV hp pL1 pLv hjW ≫
        (unitRight (M.leftPosS O hV l) (M.objW O hV hp pL1) ▷ Chains.BimCat.dualObj (M.objW O hV hp pL1)) ≫
        M.algRπW O hV hp pL1 pLv hjW =
      ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) • M.algRπW O hV hp pL1 pLv hjW :=
  Chains.BimCat.conjBy_exp _ (M.endL_coiso O hV hp pL1 pLv) (endIsoL_mid ..)
    (M.projBW_midLv_projBW O hV hp pL1 pLv hjW l)

/-- **The expectation of a left position for `N'` on `Wᵛ W`** (Lemma 15.16). -/
theorem algRπD_exp (l : Fin (M.outerFamily.slotCount O.sort false)) :
    M.algRπD O hV hp pL1 pLv hjD ≫
        (unitRight (M.leftPosS O hV l) (Chains.BimCat.dualObj (M.objW O hV hp pL1)) ▷ M.objW O hV hp pL1) ≫
        M.algRπD O hV hp pL1 pLv hjD =
      ((pair.leftSupport.card : ℂ) * (q : ℂ)⁻¹) • M.algRπD O hV hp pL1 pLv hjD :=
  Chains.BimCat.conjBy_exp _ (M.endR_coiso O hV hp pL1 pLv) (endIsoR_mid ..)
    (M.projBD_midvL_projBD O hV hp pL1 pLv hjD l)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
