module

public import SymPlGH.Paper.StarTriangle

/-!
# Lemma 16.4 (the star–triangle relation): the clauses for every dual

Let `H` be a symmetric complex Hadamard matrix of order `m ≥ 2` with unit diagonal and entries of
absolute value one, with the slices `S_a(a'', a') = m^{-1/2} H(a'', a) H(a'', a') conj H(a, a')`. A
*dual* of `H` is a matrix `Ĥ` with entries of absolute value one, `Ĥ Ĥ^* = m I` and the star–triangle
relation (`StarTriangleRel`). Every dual has the following properties
(`starTriangle_clauses`):

* (a) the columns `u_α = m^{-1/2} conj Ĥ(·, α)` are an orthonormal basis (`dualColumn_orthonormal`)
  of common eigenvectors of the slices, the eigenvalue of `S_a` on `u_α` being `Ĥ(a, α)`
  (`slice_mulVec_dualColumn`), and `S_a(a'', a') = (1/m) ∑_α conj Ĥ(a'', α) Ĥ(a, α) Ĥ(a', α)`
  (`slice_spectral`);
* (b) the sum of the row `a` of `Ĥ` is the trace of `S_a` (`dual_rowSum_eq_trace`), and all row sums
  and all column sums of `Ĥ` equal `√m` (`dual_rowSum`, `dual_colSum`); so every dual is a dual in
  the sense of `IsDual` (`StarTriangleRel.isDual`);
* (c) every other dual is obtained from `Ĥ` by a permutation of its columns
  (`StarTriangleRel.eq_perm_columns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StarTriangle

open scoped BigOperators Matrix

variable {m : ℕ}

theorem rootOrder_inv_mul_inv (hm0 : 0 < m) : (rootOrder m)⁻¹ * (rootOrder m)⁻¹ = (m : ℂ)⁻¹ := by
  rw [← mul_inv, ← sq, rootOrder_sq]

/-- The column `u_α = m^{-1/2} conj Ĥ(·, α)`. -/
def dualColumn (D : Matrix (Fin m) (Fin m) ℂ) (α : Fin m) : Fin m → ℂ :=
  fun x => (rootOrder m)⁻¹ * star (D x α)

variable {H D : Matrix (Fin m) (Fin m) ℂ}

/-- **The columns are orthonormal**: `∑_x conj u_α(x) u_γ(x) = [α = γ]`. -/
theorem dualColumn_orthonormal (hm0 : 0 < m) (h : StarTriangleRel H D) (α γ : Fin m) :
    ∑ x, star (dualColumn D α x) * dualColumn D γ x = if α = γ then 1 else 0 := by
  have e := congrFun (congrFun (h.conjTranspose_mul hm0) γ) α
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  simp only [dualColumn, star_mul', star_inv₀, star_rootOrder, star_star]
  have : ∀ x, (rootOrder m)⁻¹ * D x α * ((rootOrder m)⁻¹ * star (D x γ)) =
      ((rootOrder m)⁻¹ * (rootOrder m)⁻¹) * (star (D x γ) * D x α) := fun x => by ring
  simp_rw [this, ← Finset.mul_sum, e, rootOrder_inv_mul_inv hm0]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  by_cases hαγ : α = γ
  · subst hαγ; simp [hm']
  · simp [hαγ, Ne.symm hαγ]

/-- **The columns are complete**: `∑_α conj u_α(x) u_α(y) = [x = y]`. -/
theorem dualColumn_complete (hm0 : 0 < m) (h : StarTriangleRel H D) (x y : Fin m) :
    ∑ α, star (dualColumn D α x) * dualColumn D α y = if x = y then 1 else 0 := by
  have e := congrFun (congrFun h.2.1 x) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at e
  simp only [dualColumn, star_mul', star_inv₀, star_rootOrder, star_star]
  have : ∀ α, (rootOrder m)⁻¹ * D x α * ((rootOrder m)⁻¹ * star (D y α)) =
      ((rootOrder m)⁻¹ * (rootOrder m)⁻¹) * (D x α * star (D y α)) := fun α => by ring
  simp_rw [this, ← Finset.mul_sum, e, rootOrder_inv_mul_inv hm0]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  by_cases hxy : x = y
  · subst hxy; simp [hm']
  · simp [hxy]

/-- **Lemma 16.4(a), the spectral form**:
`S_a(a'', a') = (1/m) ∑_α conj Ĥ(a'', α) Ĥ(a, α) Ĥ(a', α)`. -/
theorem slice_spectral (hm0 : 0 < m) (h : StarTriangleRel H D) (a a'' a' : Fin m) :
    slice H a a'' a' = (m : ℂ)⁻¹ * ∑ α, star (D a'' α) * D a α * D a' α := by
  simp only [slice, Matrix.of_apply]
  rw [h.2.2 a a' a'', ← mul_assoc, rootOrder_inv_mul_inv hm0]

/-- The slices in the basis of the columns: `S_a(a'', a') = ∑_γ Ĥ(a, γ) u_γ(a'') conj u_γ(a')`. -/
theorem slice_eq_sum_columns (hm0 : 0 < m) (h : StarTriangleRel H D) (a a'' a' : Fin m) :
    slice H a a'' a' = ∑ γ, D a γ * dualColumn D γ a'' * star (dualColumn D γ a') := by
  rw [slice_spectral hm0 h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [dualColumn, star_mul', star_inv₀, star_rootOrder, star_star]
  rw [← rootOrder_inv_mul_inv hm0]
  ring

/-- **Lemma 16.4(a), the eigenvectors**: `S_a u_α = Ĥ(a, α) u_α`. -/
theorem slice_mulVec_dualColumn (hm0 : 0 < m) (h : StarTriangleRel H D) (a α : Fin m) :
    slice H a *ᵥ dualColumn D α = D a α • dualColumn D α := by
  funext a''
  simp only [Matrix.mulVec, dotProduct, slice_eq_sum_columns hm0 h, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ γ, ∑ x, D a γ * dualColumn D γ a'' * star (dualColumn D γ x) * dualColumn D α x =
      D a γ * dualColumn D γ a'' * (if γ = α then 1 else 0) := by
    intro γ
    rw [← dualColumn_orthonormal hm0 h γ α, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [e]
  simp

/-- The columns are left eigenvectors as well: `∑_x conj u_α(x) S_a(x, y) = Ĥ(a, α) conj u_α(y)`. -/
theorem dualColumn_star_mul_slice (hm0 : 0 < m) (h : StarTriangleRel H D) (a α y : Fin m) :
    ∑ x, star (dualColumn D α x) * slice H a x y = D a α * star (dualColumn D α y) := by
  simp_rw [slice_eq_sum_columns hm0 h, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ γ, ∑ x, star (dualColumn D α x) * (D a γ * dualColumn D γ x * star (dualColumn D γ y)) =
      (if α = γ then 1 else 0) * (D a γ * star (dualColumn D γ y)) := by
    intro γ
    rw [← dualColumn_orthonormal hm0 h α γ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp_rw [e]
  simp

/-- The trace of a slice is the row sum of a dual. -/
theorem dual_rowSum_eq_trace (hm0 : 0 < m) (h : StarTriangleRel H D) (a : Fin m) :
    ∑ α, D a α = (slice H a).trace := by
  simp only [Matrix.trace, Matrix.diag, slice_spectral hm0 h, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ α, ∑ x, star (D x α) * D a α * D x α = (m : ℂ) * D a α := by
    intro α
    have : ∀ x, star (D x α) * D a α * D x α = D a α * (D x α * star (D x α)) := fun x => by ring
    simp_rw [this, h.entry_unit, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [e, ← Finset.mul_sum]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul]

variable (symm : ∀ a b, H a b = H b a) (diag : ∀ a, H a a = 1) (unit : ∀ a b, ‖H a b‖ = 1)
  (had : H * Hᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))

include symm diag unit in
/-- The trace of every slice is `√m`. -/
theorem slice_trace (hm0 : 0 < m) (a : Fin m) : (slice H a).trace = rootOrder m := by
  simp only [Matrix.trace, Matrix.diag, slice, Matrix.of_apply, diag, mul_one, ← Finset.mul_sum]
  have e : ∀ x, H x a * star (H a x) = 1 := by
    intro x; rw [symm a x]; exact mul_star_of_norm (unit x a)
  simp_rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← rootOrder_sq m]
  have := rootOrder_ne_zero hm0
  field_simp

include symm diag had in
/-- The sum of the slices is `√m` times the identity. -/
theorem sum_slices (hm0 : 0 < m) : ∑ a, slice H a = rootOrder m • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  ext a'' a'
  simp only [Matrix.sum_apply, slice, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have e : ∀ a, (rootOrder m)⁻¹ * (H a'' a * H a'' a' * star (H a a')) =
      (rootOrder m)⁻¹ * H a'' a' * (H a'' a * star (H a' a)) := fun a => by rw [symm a a']; ring
  simp_rw [e, ← Finset.mul_sum]
  have hh := congrFun (congrFun had a'') a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hh
  rw [hh]
  have := rootOrder_ne_zero hm0
  by_cases hx : a'' = a'
  · subst hx; rw [diag, ← rootOrder_sq m]; simp; field_simp
  · simp [hx]

include symm diag unit in
/-- **Lemma 16.4(b), rows**: every row sum of a dual is `√m`. -/
theorem dual_rowSum (hm0 : 0 < m) (h : StarTriangleRel H D) (a : Fin m) :
    ∑ α, D a α = rootOrder m := by
  rw [dual_rowSum_eq_trace hm0 h, slice_trace symm diag unit hm0]

include symm diag had in
/-- **Lemma 16.4(b), columns**: every column sum of a dual is `√m`. -/
theorem dual_colSum (hm0 : 0 < m) (h : StarTriangleRel H D) (α : Fin m) :
    ∑ a, D a α = rootOrder m := by
  have e1 : (∑ a, slice H a) *ᵥ dualColumn D α = (∑ a, D a α) • dualColumn D α := by
    rw [Matrix.sum_mulVec, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ => slice_mulVec_dualColumn hm0 h a α
  rw [sum_slices symm diag had hm0, Matrix.smul_mulVec, Matrix.one_mulVec] at e1
  let x : Fin m := ⟨0, hm0⟩
  have hx := congrFun e1 x
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  have hne : dualColumn D α x ≠ 0 := by
    simp only [dualColumn]
    refine mul_ne_zero (inv_ne_zero (rootOrder_ne_zero hm0)) ?_
    intro h0
    have := h.entry_unit x α
    rw [star_eq_zero.mp h0, zero_mul] at this
    exact zero_ne_one this
  exact (mul_right_cancel₀ hne hx).symm

include symm diag unit had in
/-- A matrix in the star–triangle relation is a dual with row and column sums `√m`. -/
theorem StarTriangleRel.isDual (hm0 : 0 < m) (h : StarTriangleRel H D) : IsDual H D :=
  ⟨h, dual_rowSum symm diag unit hm0 h, dual_colSum symm diag had hm0 h⟩

/-- **Lemma 16.4(c)**: any two duals differ by a permutation of the columns. -/
theorem StarTriangleRel.eq_perm_columns (hm0 : 0 < m) (h : StarTriangleRel H D)
    {D' : Matrix (Fin m) (Fin m) ℂ} (h' : StarTriangleRel H D') :
    ∃ σ : Equiv.Perm (Fin m), ∀ a β, D' a β = D a (σ β) := by
  -- for every column `β` of `D'` a column `α` of `D` with the same entries
  have match1 : ∀ β, ∃ α, ∀ a, D' a β = D a α := by
    intro β
    set w := dualColumn D' β
    set c : Fin m → ℂ := fun α => ∑ x, star (dualColumn D α x) * w x
    -- `⟨u_α, S_a w⟩ = Ĥ(a, α) c_α = Ĥ'(a, β) c_α`
    have key : ∀ a α, (D a α - D' a β) * c α = 0 := by
      intro a α
      have lhs : ∑ x, star (dualColumn D α x) * (slice H a *ᵥ w) x = D a α * c α := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, c]
        rw [Finset.sum_comm]
        have : ∀ y, ∑ x, star (dualColumn D α x) * (slice H a x y * w y) =
            D a α * (star (dualColumn D α y) * w y) := by
          intro y
          rw [← mul_assoc, ← dualColumn_star_mul_slice hm0 h a α y, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
        simp_rw [this]
      have rhs : ∑ x, star (dualColumn D α x) * (slice H a *ᵥ w) x = D' a β * c α := by
        rw [slice_mulVec_dualColumn hm0 h' a β]
        simp only [Pi.smul_apply, smul_eq_mul, c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [sub_mul, ← lhs, ← rhs, sub_self]
    -- some `c_α` is not zero, since `w = ∑_α c_α u_α ≠ 0`
    have expand : ∀ y, w y = ∑ α, c α * dualColumn D α y := by
      intro y
      simp only [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ x, ∑ α, star (dualColumn D α x) * w x * dualColumn D α y =
          w x * (if x = y then 1 else 0) := by
        intro x
        rw [← dualColumn_complete hm0 h x y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [this]
      simp
    have wne : w ⟨0, hm0⟩ ≠ 0 := by
      simp only [w, dualColumn]
      refine mul_ne_zero (inv_ne_zero (rootOrder_ne_zero hm0)) ?_
      intro h0
      have := h'.entry_unit ⟨0, hm0⟩ β
      rw [star_eq_zero.mp h0] at this
      simp at this
    obtain ⟨α, hα⟩ : ∃ α, c α ≠ 0 := by
      by_contra hall
      push Not at hall
      apply wne
      rw [expand]
      simp [hall]
    exact ⟨α, fun a => (sub_eq_zero.mp ((mul_eq_zero.mp (key a α)).resolve_right hα)).symm⟩
  choose σ hσ using match1
  -- `σ` is injective: two equal columns of `D'` are one column
  have inj : Function.Injective σ := by
    intro β β' e
    by_contra hne
    have col := congrFun (congrFun (h'.conjTranspose_mul hm0) β) β'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, if_neg hne, mul_zero] at col
    have : ∑ x, star (D' x β) * D' x β' = (m : ℂ) := by
      have : ∀ x, star (D' x β) * D' x β' = 1 := by
        intro x
        rw [hσ β x, hσ β' x, e, mul_comm]
        exact h.entry_unit x (σ β')
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [this] at col
    exact (Nat.cast_ne_zero.mpr hm0.ne') col
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj), fun a β => hσ β a⟩

include symm diag unit had in
/-- **Lemma 16.4 with its three clauses.** The slices of `H` commute if and only if there is a dual
(a matrix `Ĥ` with entries of absolute value one, `Ĥ Ĥ^* = m I` and the star–triangle relation), and
every dual `Ĥ` has the following properties. (a) The columns of `m^{-1/2} conj Ĥ` are an orthonormal
basis of common eigenvectors of the slices, the eigenvalue of `S_a` on the `α`th being `Ĥ(a, α)`, and
`S_a(a'', a') = (1/m) ∑_α conj Ĥ(a'', α) Ĥ(a, α) Ĥ(a', α)`. (b) The sum of the row `a` of `Ĥ` is the
trace of `S_a`, and all row sums and all column sums are `√m`. (c) Every other dual is obtained from
`Ĥ` by a permutation of its columns. -/
theorem starTriangle_clauses (hm : 2 ≤ m) :
    ((∀ a b, Commute (slice H a) (slice H b)) ↔ ∃ D, StarTriangleRel H D) ∧
    ∀ D, StarTriangleRel H D →
      ((∀ α γ, ∑ x, star (dualColumn D α x) * dualColumn D γ x = if α = γ then 1 else 0) ∧
        (∀ a α, slice H a *ᵥ dualColumn D α = D a α • dualColumn D α) ∧
        (∀ a a'' a', slice H a a'' a' = (m : ℂ)⁻¹ * ∑ α, star (D a'' α) * D a α * D a' α)) ∧
      ((∀ a, ∑ α, D a α = (slice H a).trace) ∧ (∀ a, ∑ α, D a α = rootOrder m) ∧
        (∀ α, ∑ a, D a α = rootOrder m)) ∧
      (∀ D', StarTriangleRel H D' → ∃ σ : Equiv.Perm (Fin m), ∀ a β, D' a β = D a (σ β)) := by
  have hm0 : 0 < m := by omega
  refine ⟨(starTriangle H hm symm diag unit had).1, fun D h => ⟨⟨dualColumn_orthonormal hm0 h,
    slice_mulVec_dualColumn hm0 h, slice_spectral hm0 h⟩, ⟨dual_rowSum_eq_trace hm0 h,
    dual_rowSum symm diag unit hm0 h, dual_colSum symm diag had hm0 h⟩,
    fun D' h' => h.eq_perm_columns hm0 h'⟩⟩

end SymPlGH.Paper.StarTriangle
