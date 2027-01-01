module

public import SymPlGH.Paper.AveragingLimitPrinted

/-!
# The averaged matrix keeps the entries (Lemma 28.5(ii))

Lemma 28.5(ii) of the paper: for every matrix `N` on the row indices of the Hadamard factor with
nonnegative entries and `X := Φ^∞(N)` (`piMat`), `X(a, a') ≥ N(a, a') / m²` for all `a, a'`; in
particular `X(a, a') > 0` wherever `N(a, a') > 0`.

In the `m²` coordinates of a matrix, `Φ^∞` has a matrix `𝓔` with nonnegative entries
(`Φ^∞` keeps nonnegative matrices), symmetric and idempotent (it is an orthogonal projection,
`proj_isSymmetric`), and with rows of sum `1` (`Φ^∞(J) = J`). Hence
`𝓔(ι, ι) = ∑ 𝓔(ι, ι')² ≥ m⁻²`, and `X(ι) = ∑ 𝓔(ι', ι) N(ι') ≥ 𝓔(ι, ι) N(ι)`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.AveragedEntries

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Channel SymPlGH.Paper.AveragingLimit
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder BigOperators

section Proj

variable {C E : Type*} [Fintype C] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] (A : ProjectionAverage C E)

/-- The limit projection is symmetric. -/
theorem proj_isSymmetric (x y : E) : ⟪A.proj x, y⟫_ℂ = ⟪x, A.proj y⟫_ℂ := by
  rw [ProjectionAverage.proj_apply, ProjectionAverage.proj_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right]
  split_ifs
  · rw [inner_conj_symm]; ring
  · simp

end Proj

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}

/-- The all-ones matrix has every quotient of two columns as an eigenvector. -/
theorem eigenAll_ones (hK : K.IsHadamard) : EigenAll K (Matrix.of fun _ _ => (1 : ℂ)) := by
  intro c d
  by_cases hcd : c = d
  · subst hcd
    refine ⟨Fintype.card ι, ?_⟩
    ext r
    have hw : ∀ s, w K c c s = 1 := fun s => by
      simp only [w]; exact Unitary.mul_star_self_of_mem (hK.apply_mem s c)
    simp [Matrix.mulVec, dotProduct, hw]
  · refine ⟨0, ?_⟩
    ext r
    have hsum : ∑ s, w K c d s = 0 := by
      have h := congrFun (congrFun hK.conjTranspose_mul d) c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Ne.symm hcd, ↓reduceIte, mul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [w, Complex.star_def]
      ring
    simp [Matrix.mulVec, dotProduct, hsum]

variable (hK : K.IsHadamard) [Nonempty ι]
include hK

/-- The coordinate `(i, j)` unit vector. -/
abbrev unitV (i : ι × ι) : EuclideanSpace ℂ (ι × ι) := EuclideanSpace.single i (1 : ℂ)

/-- The matrix of `Φ^∞` in the coordinates: `𝓔(i, j) = Φ^∞(E_i)(j)`. -/
def projEntry (i j : ι × ι) : ℂ := (channel hK).proj (unitV i) j

theorem piMat_apply (X : Matrix ι ι ℂ) (a a' : ι) :
    piMat hK X a a' = (channel hK).proj (vec X) (a, a') := rfl

theorem vec_ofLp (X : Matrix ι ι ℂ) (i : ι × ι) : (vec X) i = X i.1 i.2 := rfl

theorem vec_eq_sum (X : Matrix ι ι ℂ) : vec X = ∑ j, X j.1 j.2 • unitV j := by
  ext i
  simp [vec_ofLp hK, Pi.single_apply, Finset.sum_apply]

theorem proj_vec_apply (X : Matrix ι ι ℂ) (i : ι × ι) :
    (channel hK).proj (vec X) i = ∑ j, X j.1 j.2 * projEntry hK j i := by
  rw [vec_eq_sum hK, map_sum]
  simp [projEntry, map_smul]

theorem projEntry_nonneg (i j : ι × ι) : 0 ≤ projEntry hK i j := by
  have h := piMat_nonneg hK (X := Matrix.of fun a b => if (a, b) = i then (1 : ℂ) else 0)
    (fun s s' => by simp only [Matrix.of_apply]; split_ifs <;> simp) j.1 j.2
  have hv : vec (Matrix.of fun a b => if (a, b) = i then (1 : ℂ) else 0) = unitV i := by
    ext k
    simp [vec_ofLp hK, Pi.single_apply, eq_comm]
  rw [piMat_apply hK, hv] at h
  exact h

theorem projEntry_real (i j : ι × ι) : projEntry hK i j = ((projEntry hK i j).re : ℂ) := by
  have h := projEntry_nonneg hK i j
  apply Complex.ext
  · simp
  · simp [(Complex.nonneg_iff.mp h).2.symm]

theorem projEntry_symm (i j : ι × ι) : projEntry hK i j = projEntry hK j i := by
  have h := proj_isSymmetric (channel hK) (unitV i) (unitV j)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at h
  simp only [map_one, one_mul] at h
  -- `conj 𝓔(i, j) = 𝓔(j, i)`
  have h' : conj (projEntry hK i j) = projEntry hK j i := h
  rw [projEntry_real hK i j, Complex.conj_ofReal] at h'
  rw [projEntry_real hK i j]
  exact h'

theorem projEntry_idem (i i' : ι × ι) :
    ∑ j, projEntry hK i j * projEntry hK j i' = projEntry hK i i' := by
  have h := (channel hK).proj_proj (unitV i)
  have hv : (channel hK).proj (unitV i) = vec (Matrix.of fun a b => projEntry hK i (a, b)) := by
    ext k; rfl
  have := congrArg (fun v => v i') h
  simp only at this
  rw [hv, proj_vec_apply hK] at this
  simpa [Matrix.of_apply, projEntry, vec_ofLp hK] using this

theorem projEntry_rowSum (i : ι × ι) : ∑ j, projEntry hK i j = 1 := by
  have h := piMat_of_eigenAll hK (eigenAll_ones hK)
  have := congrArg (fun X => X i.1 i.2) h
  simp only [piMat_apply hK, proj_vec_apply hK, Matrix.of_apply, one_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => projEntry_symm hK i j

/-- The diagonal of `𝓔` is at least `m⁻²`. -/
theorem projEntry_diag_ge (i : ι × ι) :
    ((Fintype.card ι : ℝ) ^ 2)⁻¹ ≤ (projEntry hK i i).re := by
  set q : ι × ι → ℝ := fun j => (projEntry hK i j).re with hq
  have hsum : ∑ j, q j = 1 := by
    have := congrArg Complex.re (projEntry_rowSum hK i)
    simpa [hq, Complex.re_sum] using this
  have hdiag : (projEntry hK i i).re = ∑ j, q j ^ 2 := by
    have := congrArg Complex.re (projEntry_idem hK i i)
    rw [← this, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [projEntry_symm hK j i, projEntry_real hK i j]
    simp [hq, sq]
  -- Cauchy–Schwarz: `(∑ q)² ≤ m² ∑ q²`
  have hcs : (∑ j, q j) ^ 2 ≤ (Fintype.card (ι × ι) : ℝ) * ∑ j, q j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := q)
    simpa using this
  rw [hsum, Fintype.card_prod] at hcs
  rw [hdiag]
  have hm : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
  rw [inv_le_iff_one_le_mul₀ hm]
  push_cast at hcs
  nlinarith [hcs]

/-- **Lemma 28.5(ii).** For every matrix `N` on the row indices with nonnegative entries and
`X := Φ^∞(N)`, `X(a, a') ≥ N(a, a') / m²` for all `a, a'`. -/
theorem piMat_ge (N : Matrix ι ι ℂ) (hN : ∀ s s', 0 ≤ N s s') (a a' : ι) :
    N a a' / ((Fintype.card ι : ℂ) ^ 2) ≤ piMat hK N a a' := by
  rw [piMat_apply hK, proj_vec_apply hK]
  have hterm : ∀ j, 0 ≤ N j.1 j.2 * projEntry hK j (a, a') := fun j =>
    mul_nonneg (hN _ _) (projEntry_nonneg hK _ _)
  have hsingle : N a a' * projEntry hK (a, a') (a, a') ≤
      ∑ j, N j.1 j.2 * projEntry hK j (a, a') :=
    Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ (a, a'))
  refine le_trans ?_ hsingle
  have hdiag := projEntry_diag_ge hK (a, a')
  rw [projEntry_real hK (a, a') (a, a')]
  have hNr : N a a' = ((N a a').re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(Complex.nonneg_iff.mp (hN a a')).2.symm]
  have hNn : 0 ≤ (N a a').re := (Complex.nonneg_iff.mp (hN a a')).1
  rw [hNr]
  have : ((N a a').re : ℂ) / ((Fintype.card ι : ℂ) ^ 2) =
      (((N a a').re / (Fintype.card ι : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_mul, Complex.real_le_real, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hdiag hNn

/-- **Lemma 28.5(ii), second half**: `X(a, a') > 0` wherever `N(a, a') > 0`. -/
theorem piMat_pos (N : Matrix ι ι ℂ) (hN : ∀ s s', 0 ≤ N s s') {a a' : ι}
    (hpos : 0 < N a a') : 0 < piMat hK N a a' := by
  refine lt_of_lt_of_le ?_ (piMat_ge hK N hN a a')
  have hm : (0 : ℂ) < (Fintype.card ι : ℂ) ^ 2 := by
    have : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by positivity
    exact_mod_cast this
  exact div_pos hpos hm

end SymPlGH.Paper.AveragedEntries
