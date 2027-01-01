module

public import SymPlGH.Problem.PoleRegularPowers

/-!
# Separation by regular column Gram support

A row ratio that agrees across the nonzero entries of a regular
column Gram commutes with each level Gram. This commutation lifts
to the column range, where diagonal level projections preserve the
range. The two rows then have the same weight.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix ComplexOrder

variable {X Y : Type*} [Fintype X] [Fintype Y]

omit [Fintype Y] in
private theorem poleLevelGram_eq_matrix
    [DecidableEq X] (A : Matrix X Y ℂ) (w : X → ℝ) (level : ℝ) :
    poleLevelGram A w level = Aᴴ * levelProjector w level * A := by
  classical
  ext a b
  unfold poleLevelGram levelProjector
  rw [Finset.sum_filter, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  by_cases hit : w i = level <;> simp [hit]

omit [Fintype Y] in
private theorem polePowerGram_zero_eq (A : Matrix X Y ℂ) (w : X → ℝ) :
    polePowerGram A w 0 = Aᴴ * A := by
  ext a b
  simp only [polePowerGram, pow_zero, one_mul, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem matrix_mul_diagonal_eq_diagonal_mul
    [DecidableEq Y] (Q : Matrix Y Y ℂ) (r : Y → ℂ)
    (zeros : ∀ a b, r a ≠ r b → Q a b = 0) :
    Q * Matrix.diagonal r = Matrix.diagonal r * Q := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases same : r a = r b
  · rw [same, mul_comm]
  · rw [zeros a b same, mul_zero, zero_mul]

private theorem eq_of_conjTranspose_mulVec_eq_on_range
    (A : Matrix X Y ℂ) {x y : X → ℂ}
    (hx : x ∈ LinearMap.range A.mulVecLin) (hy : y ∈ LinearMap.range A.mulVecLin)
    (projected : Aᴴ *ᵥ x = Aᴴ *ᵥ y) : x = y := by
  have subLive := Submodule.sub_mem (LinearMap.range A.mulVecLin) hx hy
  obtain ⟨v, hv⟩ := subLive
  change A *ᵥ v = x - y at hv
  have killed : (Aᴴ * A).mulVecLin v = 0 := by
    change (Aᴴ * A) *ᵥ v = 0
    rw [← Matrix.mulVec_mulVec, hv]
    change Aᴴ.mulVecLin (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr projected
  have ker : v ∈ LinearMap.ker (Aᴴ * A).mulVecLin := killed
  rw [Matrix.ker_mulVecLin_conjTranspose_mul_self] at ker
  exact sub_eq_zero.mp (hv.symm.trans ker)

/-- If the ratio of two rows is constant along every active column
pair of a regular power, invariant level projections force the two
weights to be equal. The column range may be a proper subspace. -/
theorem weight_eq_of_regular_pole_ratio
    [DecidableEq X] (A : Matrix X Y ℂ) (w : X → ℝ) {k : ℕ}
    (regular : IsRegularPolePower A w k)
    (preserves : ∀ level (z : X → ℂ), z ∈ LinearMap.range A.mulVecLin →
      levelProjector w level *ᵥ z ∈ LinearMap.range A.mulVecLin)
    (x y : X) (a₀ : Y) (live : A x a₀ ≠ 0)
    (r : Y → ℂ) (ratio : ∀ a, A x a = r a * A y a)
    (agrees : ∀ a b, polePowerGram A w k a b ≠ 0 → r a = r b) :
    w x = w y := by
  classical
  by_contra distinct
  let R : Matrix Y Y ℂ := Matrix.diagonal r
  let P := levelProjector w (w x)
  have levelZero (l : ℝ) (a b : Y) (different : r a ≠ r b) :
      poleLevelGram A w l a b = 0 := by
    by_contra active
    exact different (agrees a b ((regular a b).mpr ⟨l, active⟩))
  have levelComm : (Aᴴ * P * A) * R = R * (Aᴴ * P * A) := by
    apply matrix_mul_diagonal_eq_diagonal_mul
    intro a b different
    change (Aᴴ * levelProjector w (w x) * A) a b = 0
    rw [← poleLevelGram_eq_matrix]
    exact levelZero _ _ _ different
  have baseComm : (Aᴴ * A) * R = R * (Aᴴ * A) := by
    apply matrix_mul_diagonal_eq_diagonal_mul
    intro a b different
    rw [← polePowerGram_zero_eq A w, polePowerGram_eq_level_sum]
    apply Finset.sum_eq_zero
    intro l _
    simp only [levelZero l a b different, mul_zero]
  have row (v : Y → ℂ) : (A *ᵥ v) x = (A *ᵥ (R *ᵥ v)) y := by
    change (∑ a, A x a * v a) = ∑ a, A y a * (R *ᵥ v) a
    apply Finset.sum_congr rfl
    intro a _
    change A x a * v a = A y a * ((Matrix.diagonal r) *ᵥ v) a
    rw [ratio a, Matrix.mulVec_diagonal]
    ac_rfl
  let e : Y → ℂ := Pi.single a₀ 1
  obtain ⟨t, chosen⟩ := preserves (w x) (A *ᵥ e) ⟨e, rfl⟩
  change A *ᵥ t = P *ᵥ (A *ᵥ e) at chosen
  have lifted :
      A *ᵥ (R *ᵥ t) = P *ᵥ (A *ᵥ (R *ᵥ e)) := by
    apply eq_of_conjTranspose_mulVec_eq_on_range A ⟨R *ᵥ t, rfl⟩
      (preserves (w x) (A *ᵥ (R *ᵥ e)) ⟨R *ᵥ e, rfl⟩)
    change Aᴴ *ᵥ (A *ᵥ (R *ᵥ t)) = Aᴴ *ᵥ (P *ᵥ (A *ᵥ (R *ᵥ e)))
    calc
      _ = ((Aᴴ * A) * R) *ᵥ t := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = R *ᵥ (Aᴴ *ᵥ (A *ᵥ t)) := by
        rw [baseComm]
        simp only [Matrix.mulVec_mulVec]
      _ = R *ᵥ (Aᴴ *ᵥ (P *ᵥ (A *ᵥ e))) := by rw [chosen]
      _ = (R * (Aᴴ * P * A)) *ᵥ e := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by
        rw [← levelComm]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have selectX : (P *ᵥ (A *ᵥ e)) x = A x a₀ := by
    simp [P, levelProjector, Matrix.mulVec_diagonal, e]
  have selectY : (P *ᵥ (A *ᵥ (R *ᵥ e))) y = 0 := by
    simp [P, levelProjector, Matrix.mulVec_diagonal, Ne.symm distinct]
  apply live
  calc
    A x a₀ = (P *ᵥ (A *ᵥ e)) x := selectX.symm
    _ = (A *ᵥ t) x := congrFun chosen.symm x
    _ = (A *ᵥ (R *ᵥ t)) y := row t
    _ = (P *ᵥ (A *ᵥ (R *ᵥ e))) y := congrFun lifted y
    _ = 0 := selectY

end SymPlGH.TwoSorted
