module

public import SymPlGH.Problem.Projecting.ProjectingHalfScaledRegular
public import SymPlGH.Evaluation.Parity.OpenSpider

/-!
# The star–triangle relation (Lemma 16.4)

Let `H` be a symmetric complex Hadamard matrix of order `m ≥ 2` with unit
diagonal and entries of absolute value one. Its slices are

  `S_a(a'', a') = m^{-1/2} H(a'', a) H(a'', a') conj H(a, a')`.

**Lemma 16.4** (`starTriangle`): the slices commute if and only if there is a
matrix `D` of order `m` with entries of absolute value one, `D Dᴴ = m I` and

  `H(a'', a) H(a'', a') conj H(a, a') = m^{-1/2} ∑_α conj D(a'', α) D(a, α) D(a', α)`

for all `a, a', a''`; and then `D` can be taken with all its row sums and all
its column sums equal to `√m` (`IsDual`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.StarTriangle

open SymPlGH.ProjectingSpider
open scoped BigOperators Matrix

variable {m : ℕ}

/-- `√m` as a complex number. -/
abbrev rootOrder (m : ℕ) : ℂ := ((Real.sqrt (m : ℝ) : ℝ) : ℂ)

/-- The slice `S_a(a'', a') = m^{-1/2} H(a'', a) H(a'', a') conj H(a, a')`, rows
indexed by the apex `a''` and columns by the second index `a'` of the base. -/
def slice (H : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a'' a' => (rootOrder m)⁻¹ * (H a'' a * H a'' a' * star (H a a'))

/-- The star–triangle relation of `H` and `D`, with entries of `D` of absolute
value one and `D Dᴴ = m I`. -/
def StarTriangleRel (H D : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ a α, ‖D a α‖ = 1) ∧ D * Dᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ∧
    ∀ a a' a'', H a'' a * H a'' a' * star (H a a') =
      (rootOrder m)⁻¹ * ∑ α, star (D a'' α) * D a α * D a' α

/-- A dual of `H`: the star–triangle relation, with all row sums and all
column sums of `D` equal to `√m`. -/
def IsDual (H D : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  StarTriangleRel H D ∧ (∀ a, ∑ α, D a α = rootOrder m) ∧ (∀ α, ∑ a, D a α = rootOrder m)

theorem star_rootOrder (m : ℕ) : star (rootOrder m) = rootOrder m := Complex.conj_ofReal _

theorem rootOrder_sq (m : ℕ) : rootOrder m ^ 2 = (m : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp

theorem rootOrder_ne_zero (hm : 0 < m) : rootOrder m ≠ 0 := by
  intro h
  have h2 := rootOrder_sq m
  rw [h] at h2
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  exact this (by simpa using h2.symm)

theorem mul_star_of_norm {z : ℂ} (h : ‖z‖ = 1) : z * star z = 1 := by
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  have e := Complex.mul_conj z
  rw [hns] at e
  simpa only [Complex.star_def] using (by exact_mod_cast e : z * (starRingEnd ℂ) z = 1)

theorem norm_of_mul_star {z : ℂ} (h : z * star z = 1) : ‖z‖ = 1 := by
  have e := Complex.mul_conj z
  rw [← Complex.star_def, h] at e
  have hns : Complex.normSq z = 1 := by exact_mod_cast e.symm
  rw [Complex.normSq_eq_norm_sq] at hns
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith [sq_nonneg (‖z‖ - 1), sq_nonneg (‖z‖ + 1)]

/-- The library slice is the entrywise conjugate of the printed slice. -/
theorem triangleSlice_eq_map_star (H : Matrix (Fin m) (Fin m) ℂ) (symm : ∀ a b, H a b = H b a)
    (a : Fin m) : triangleSlice H (rootOrder m) a = (slice H a).map star := by
  ext i j
  simp only [triangleSlice, slice, Matrix.map_apply, Matrix.of_apply, star_mul', star_inv₀,
    star_rootOrder, star_star, symm a i]
  ring

theorem commute_map_star_iff (X Y : Matrix (Fin m) (Fin m) ℂ) :
    Commute (X.map star) (Y.map star) ↔ Commute X Y := by
  have hmul (A B : Matrix (Fin m) (Fin m) ℂ) : (A * B).map star = A.map star * B.map star := by
    change (starRingEnd ℂ).mapMatrix (A * B) = (starRingEnd ℂ).mapMatrix A * (starRingEnd ℂ).mapMatrix B
    exact map_mul _ _ _
  have hinv (A : Matrix (Fin m) (Fin m) ℂ) : (A.map star).map star = A := by
    ext i j; simp
  constructor
  · intro h
    have e := congrArg (fun Z : Matrix (Fin m) (Fin m) ℂ => Z.map star) h.eq
    simp only [← hmul, hinv] at e
    exact e
  · intro h
    unfold Commute SemiconjBy
    rw [← hmul, ← hmul, h.eq]

theorem StarTriangleRel.conjTranspose_mul {H D : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m)
    (h : StarTriangleRel H D) : Dᴴ * D = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  have h1 : D * ((m : ℂ)⁻¹ • Dᴴ) = 1 := by
    rw [Matrix.mul_smul, h.2.1, smul_smul, inv_mul_cancel₀ hm', one_smul]
  have h2 := mul_eq_one_comm.mp h1
  rw [Matrix.smul_mul] at h2
  have h3 := congrArg (fun Z : Matrix (Fin m) (Fin m) ℂ => (m : ℂ) • Z) h2
  simp only [smul_smul, mul_inv_cancel₀ hm', one_smul] at h3
  exact h3

/-- The matrix `m^{-1/2} D` of the star–triangle relation is unitary. -/
theorem StarTriangleRel.unitary {H D : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m)
    (h : StarTriangleRel H D) :
    ((rootOrder m)⁻¹ • D)ᴴ * ((rootOrder m)⁻¹ • D) = 1 := by
  have hs0 : rootOrder m ≠ 0 := rootOrder_ne_zero hm0
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    h.conjTranspose_mul hm0, smul_smul, star_inv₀, star_rootOrder]
  rw [← rootOrder_sq m]
  have : (rootOrder m)⁻¹ * ((rootOrder m)⁻¹ * rootOrder m ^ 2) = 1 := by field_simp
  rw [this, one_smul]

/-- The star–triangle relation in the form `TriangleLaw H (m^{-1/2} D)`. -/
theorem StarTriangleRel.triangleLaw {H D : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m)
    (h : StarTriangleRel H D) : TriangleLaw H ((rootOrder m)⁻¹ • D) := by
  have hs0 : rootOrder m ≠ 0 := rootOrder_ne_zero hm0
  intro i f s
  change H i f * H i s * star (H f s) =
    (m : ℂ) * ∑ r, star (((rootOrder m)⁻¹ • D) i r) * ((rootOrder m)⁻¹ • D) f r *
      ((rootOrder m)⁻¹ • D) s r
  rw [h.2.2 f s i]
  simp only [Matrix.smul_apply, smul_eq_mul, star_mul', star_inv₀, star_rootOrder]
  rw [← rootOrder_sq m]
  have e : ∀ r, (rootOrder m)⁻¹ * star (D i r) * ((rootOrder m)⁻¹ * D f r) *
      ((rootOrder m)⁻¹ * D s r) = (rootOrder m)⁻¹ ^ 3 * (star (D i r) * D f r * D s r) :=
    fun r => by ring
  simp only [e, ← Finset.mul_sum]
  field_simp

/-- The columns of `m^{-1/2} D` sum to one for a dual `D`. -/
theorem IsDual.colSum_one {H D : Matrix (Fin m) (Fin m) ℂ} (hm0 : 0 < m) (h : IsDual H D)
    (α : Fin m) : ∑ a, ((rootOrder m)⁻¹ • D) a α = 1 := by
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.2.2 α]
  exact inv_mul_cancel₀ (rootOrder_ne_zero hm0)

/-- The entries of a matrix in the star–triangle relation are units. -/
theorem StarTriangleRel.entry_unit {H D : Matrix (Fin m) (Fin m) ℂ} (h : StarTriangleRel H D)
    (a α : Fin m) : D a α * star (D a α) = 1 :=
  mul_star_of_norm (h.1 a α)

/-- **Lemma 16.4** (the star–triangle relation). For a symmetric complex
Hadamard matrix `H` of order `m ≥ 2` with unit diagonal and entries of absolute
value one, the slices of `H` commute if and only if there is a matrix `D` of
order `m` with entries of absolute value one, `D Dᴴ = m I` and the star–triangle
relation; and then `D` can be taken with all its row sums and all its column
sums equal to `√m`. -/
theorem starTriangle (H : Matrix (Fin m) (Fin m) ℂ) (hm : 2 ≤ m) (symm : ∀ a b, H a b = H b a)
    (diag : ∀ a, H a a = 1) (unit : ∀ a b, ‖H a b‖ = 1)
    (had : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ((∀ a b, Commute (slice H a) (slice H b)) ↔ ∃ D, StarTriangleRel H D) ∧
      ((∀ a b, Commute (slice H a) (slice H b)) → ∃ D, IsDual H D) := by
  have hm0 : 0 < m := by omega
  have hs0 : rootOrder m ≠ 0 := rootOrder_ne_zero hm0
  have hsq := rootOrder_sq m
  have hunit : ∀ a b, H a b * star (H a b) = 1 := fun a b => mul_star_of_norm (unit a b)
  -- the forward direction, with row and column sums `√m`
  have forward : (∀ a b, Commute (slice H a) (slice H b)) → ∃ D, IsDual H D := by
    intro hc
    let P : ProjectingHalf m :=
      { H := H, scale := rootOrder m, order_ge_two := hm, scale_sq := hsq,
        scale_real := star_rootOrder m, symmetric := symm, diagonal_one := diag,
        row_hadamard := had, entry_unit := hunit,
        slices_commute := fun a b => by
          rw [triangleSlice_eq_map_star H symm a, triangleSlice_eq_map_star H symm b,
            commute_map_star_iff]
          exact hc a b }
    obtain ⟨G, F, hF, -, -, -, tri, -, hFF, hFu, hFc, hFr⟩ := P.exists_regular_block
    refine ⟨F, ⟨fun a α => norm_of_mul_star (hFu a α), hFF, fun a a' a'' => ?_⟩, hFr, hFc⟩
    have t := tri a'' a a'
    change H a'' a * H a'' a' * star (H a a') = (m : ℂ) * ∑ r, star (G a'' r) * G a r * G a' r at t
    have hPs : P.scale = rootOrder m := rfl
    rw [t]
    subst hF
    simp only [Matrix.smul_apply, smul_eq_mul, hPs, star_mul', star_rootOrder]
    rw [← hsq]
    have e : ∀ r, rootOrder m * star (G a'' r) * (rootOrder m * G a r) * (rootOrder m * G a' r) =
        rootOrder m ^ 3 * (star (G a'' r) * G a r * G a' r) := fun r => by ring
    simp only [e, ← Finset.mul_sum]
    field_simp
  refine ⟨⟨fun hc => ?_, fun ⟨D, _hDu, hDD, hrel⟩ => ?_⟩, forward⟩
  · obtain ⟨D, hD, -⟩ := forward hc
    exact ⟨D, hD⟩
  · -- the converse: the slices are diagonal in the columns of `m^{-1/2} D`
    let T : SymPlGH.Evaluation.Parity.TriangleData m :=
      { H := H, scale := rootOrder m, order_pos := hm0, scale_sq := hsq,
        scale_real := star_rootOrder m, symmetric := symm, diagonal_one := diag,
        row_hadamard := had, entry_unit := hunit }
    let G : Matrix (Fin m) (Fin m) ℂ := (rootOrder m)⁻¹ • D
    have hGu : Gᴴ * G = 1 := StarTriangleRel.unitary hm0 ⟨_hDu, hDD, hrel⟩
    have tri : TriangleLaw T.H G := StarTriangleRel.triangleLaw hm0 ⟨_hDu, hDD, hrel⟩
    intro a b
    have h := T.slices_commute_of_triangleLaw G hGu tri a b
    change Commute (triangleSlice H (rootOrder m) a) (triangleSlice H (rootOrder m) b) at h
    rwa [triangleSlice_eq_map_star H symm a, triangleSlice_eq_map_star H symm b,
      commute_map_star_iff] at h

end SymPlGH.Paper.StarTriangle
