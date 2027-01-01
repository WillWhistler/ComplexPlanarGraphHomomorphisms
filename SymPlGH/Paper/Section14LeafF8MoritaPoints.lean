module

public import SymPlGH.Paper.Section14LeafF8ColumnBridge

/-!
# The blocks of a regular range with a basis of points

When the regular range of a record datum has an orthonormal basis of points in which the product is pointwise
(`PointBasis`), the reference is commutative, so every block of a set of Morita lines has size one, and the unit of
every block is one basis vector (`exists_unit_eq_basis`): an idempotent is a sum of basis vectors over a set of
points, the units of distinct blocks are orthogonal, and the units span the regular range, so no unit contains two
points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.LeafF8.Column

open Matrix SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {ι : Type} [Fintype ι] [DecidableEq ι]
  {b : ι → R.Reg → ℂ}

theorem embVec_prod (z z' : R.Reg → L.K) :
    embVec (R.prod z z') = embMat R.mul *ᵥ kv (embVec z) (embVec z') := by
  funext i
  simp [embVec, RecordDatum.prod, embMat, kv, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc]

theorem embVec_injective {z z' : R.Reg → L.K} (h : embVec z = embVec z') : z = z' := by
  funext i
  exact L.complexEmbedding.injective (congrFun h i)

theorem embVec_zero : embVec (0 : R.Reg → L.K) = 0 := by
  funext i; simp [embVec]

variable (pb : PointBasis (embMat R.mul) (embVec R.unit) b)
include pb

theorem mul_kv_comm (x y : R.Reg → ℂ) : embMat R.mul *ᵥ kv x y = embMat R.mul *ᵥ kv y x := by
  rw [mul_kv pb, mul_kv pb]
  simp_rw [mul_comm (coef b _ x)]

/-- The coefficients of an idempotent are `0` or `1`. -/
theorem coef_of_idem (u : R.Reg → ℂ) (hu : embMat R.mul *ᵥ kv u u = u) (τ : ι) :
    coef b τ u = 0 ∨ coef b τ u = 1 := by
  have h := congrArg (coef b τ) hu
  rw [mul_kv pb, coef_sum] at h
  simp_rw [coef_smul, coef_basis pb] at h
  rw [Finset.sum_eq_single τ (fun σ _ hσ => by simp [Ne.symm hσ]) (by simp)] at h
  simp only [ite_true, mul_one] at h
  have : coef b τ u * (coef b τ u - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

variable (M : MoritaLines R laws)

/-- **Every block has size one**: the reference is commutative. -/
theorem size_eq_one (c : Fin M.blocks) : M.size c = 1 := by
  have hpos := M.size_pos c
  by_contra hne
  have h2 : 1 < M.size c := by omega
  set j0 : Fin (M.size c) := ⟨0, hpos⟩
  set j1 : Fin (M.size c) := ⟨1, h2⟩
  have e1 : R.prod (M.unit c j0 j1) (M.unit c j0 j0) = 0 := by
    rw [M.unit_mul, dif_pos rfl]
    have : j1 ≠ j0 := by simp [j0, j1, Fin.ext_iff]
    simp [this]
  have e2 : R.prod (M.unit c j0 j0) (M.unit c j0 j1) = M.unit c j0 j1 := by
    rw [M.unit_mul, dif_pos rfl]
    simp
  apply M.unit_ne c j0 j1
  apply embVec_injective
  rw [embVec_zero, ← e2, embVec_prod, mul_kv_comm pb, ← embVec_prod, e1, embVec_zero]

/-- The unit of a block. -/
def blockU (c : Fin M.blocks) : R.Reg → ℂ := embVec (M.unit c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩)

theorem fin_eq_zero (c : Fin M.blocks) (j : Fin (M.size c)) : j = ⟨0, M.size_pos c⟩ := by
  apply Fin.ext
  have h1 := j.isLt
  have h2 := size_eq_one pb M c
  simp only
  omega

theorem blockU_idem (c : Fin M.blocks) : embMat R.mul *ᵥ kv (blockU M c) (blockU M c) = blockU M c := by
  unfold blockU
  rw [← embVec_prod, M.unit_mul, dif_pos rfl]
  simp

theorem blockU_orth (c c' : Fin M.blocks) (h : c ≠ c') :
    embMat R.mul *ᵥ kv (blockU M c) (blockU M c') = 0 := by
  unfold blockU
  rw [← embVec_prod, M.unit_mul, dif_neg h, embVec_zero]

theorem blockU_span (v : R.Reg → ℂ) : ∃ lam : Fin M.blocks → ℂ, v = ∑ c, lam c • blockU M c := by
  classical
  have hsingle : ∀ i : R.Reg, ∃ lam : Fin M.blocks → ℂ, (Pi.single i 1 : R.Reg → ℂ) = ∑ c, lam c • blockU M c := by
    intro i
    refine ⟨fun c => L.complexEmbedding (M.coord (Pi.single i 1) c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩), ?_⟩
    have he := congrArg embVec (M.expand (Pi.single i 1))
    have hl : embVec (Pi.single i (1 : L.K) : R.Reg → L.K) = Pi.single i 1 := by
      funext j; by_cases hj : j = i
      · subst hj; simp [embVec]
      · simp [embVec, Pi.single_apply, hj]
    rw [hl] at he
    rw [he]
    funext l
    simp only [embVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, blockU]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsub : ∀ j : Fin (M.size c), j = ⟨0, M.size_pos c⟩ := fin_eq_zero pb M c
    rw [Fintype.sum_eq_single ⟨0, M.size_pos c⟩ (fun j hj => absurd (hsub j) hj),
      Fintype.sum_eq_single ⟨0, M.size_pos c⟩ (fun j hj => absurd (hsub j) hj)]
  choose lam hlam using hsingle
  refine ⟨fun c => ∑ i, v i * lam i c, ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : R.Reg → ℂ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp_rw [hlam, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

/-- **The unit of every block is one basis vector.** -/
theorem exists_unit_eq_basis (c : Fin M.blocks) : ∃ q : ι, blockU M c = b q := by
  classical
  have hidem := fun c' => coef_of_idem pb (blockU M c') (blockU_idem pb M c')
  -- orthogonality of the coefficients of distinct blocks
  have horth : ∀ c' c'' (τ : ι), c' ≠ c'' → coef b τ (blockU M c') * coef b τ (blockU M c'') = 0 := by
    intro c' c'' τ h
    have := congrArg (coef b τ) (blockU_orth pb M c' c'' h)
    rw [mul_kv pb, coef_sum] at this
    simp_rw [coef_smul, coef_basis pb] at this
    rw [Finset.sum_eq_single τ (fun σ _ hσ => by simp [Ne.symm hσ]) (by simp)] at this
    simpa [coef] using this
  -- some coefficient of the unit is one
  obtain ⟨τ, hτ⟩ : ∃ τ, coef b τ (blockU M c) = 1 := by
    by_contra hcon
    push_neg at hcon
    apply M.unit_ne c ⟨0, M.size_pos c⟩ ⟨0, M.size_pos c⟩
    apply embVec_injective
    rw [embVec_zero]
    refine eq_zero_of_coef pb _ fun σ => ?_
    rcases hidem c σ with h | h
    · exact h
    · exact absurd h (hcon σ)
  -- no other coefficient is one
  have huniq : ∀ τ', coef b τ' (blockU M c) = 1 → τ' = τ := by
    intro τ' hτ'
    by_contra hne
    obtain ⟨lam, hlam⟩ := blockU_span pb M (b τ)
    have hothers : ∀ σ, coef b σ (blockU M c) = 1 → ∀ c', c' ≠ c → coef b σ (blockU M c') = 0 := by
      intro σ hσ c' hc'
      have := horth c' c σ hc'
      rw [hσ, mul_one] at this
      exact this
    have k1 := congrArg (coef b τ) hlam
    have k2 := congrArg (coef b τ') hlam
    rw [coef_basis pb, coef_sum] at k1 k2
    simp_rw [coef_smul] at k1 k2
    rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [hothers τ hτ c' hc', mul_zero]) (by simp), hτ, mul_one]
      at k1
    rw [Finset.sum_eq_single c (fun c' _ hc' => by rw [hothers τ' hτ' c' hc', mul_zero]) (by simp), hτ', mul_one]
      at k2
    simp only [if_true] at k1
    rw [if_neg hne] at k2
    rw [← k1] at k2
    exact one_ne_zero k2.symm
  refine ⟨τ, ?_⟩
  rw [pb.span (blockU M c)]
  rw [Finset.sum_eq_single τ]
  · rw [hτ, one_smul]
  · intro σ _ hσ
    rcases hidem c σ with h | h
    · rw [h, zero_smul]
    · exact absurd (huniq σ h) hσ
  · simp

end SymPlGH.Paper.LeafF8.Column
