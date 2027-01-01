module

public import SymPlGH.Problem.CompensatedClassLift
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Curvature from positive Hadamard powers

For a contracting positive cube table, a two-step path that leaves
the Boolean interval has a strictly smaller product of edge weights.
After the direct weight is divided out, exactly the interval terms
survive. A triangle bound for the compensated tables determines
the phase using just positive Hadamard powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open Filter Topology
open scoped Matrix Classical

variable {d : ℕ}

/-- The complex realization of the positive cube kernel. -/
def cubePositiveKernel (r : Fin d → ℝ) : Matrix (Cube d) (Cube d) ℂ :=
  cubeCoordinateProduct (fun i => (r i : ℂ))

/-- The compensated square at the specified positive Hadamard power,
with the same coordinate labelling at every power. -/
def compensatedCubePowerSquare (phase : Matrix (Cube d) (Cube d) ℂ)
    (r : Fin d → ℝ) (n : ℕ) : Matrix (Cube d) (Cube d) ℂ :=
  phaseCompensatedClassSquare phase (fun x y => cubePositiveKernel r x y ^ n)

private def intervalPenalty (r : Fin d → ℝ) (x z y : Cube d) : ℝ :=
  ∏ j, if x j = y j ∧ z j ≠ x j then (r j) ^ 2 else 1

private theorem cubePositiveKernel_via (r : Fin d → ℝ) (x z y : Cube d) :
    cubePositiveKernel r x z * cubePositiveKernel r z y =
      cubePositiveKernel r x y * (intervalPenalty r x z y : ℂ) := by
  simp only [cubePositiveKernel, cubeCoordinateProduct, intervalPenalty, Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases x j <;> cases y j <;> cases z j <;> simp [pow_two]

/-- The cube kernel of positive weights has no zero entries. -/
theorem cubePositiveKernel_ne_zero (r : Fin d → ℝ) (positive : ∀ j, 0 < r j)
    (x y : Cube d) : cubePositiveKernel r x y ≠ 0 := by
  unfold cubePositiveKernel cubeCoordinateProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases same : x j = y j
  · simp [same]
  · simp [same, (positive j).ne']

private theorem intervalPenalty_tendsto (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1) (x z y : Cube d) :
    Tendsto (fun n : ℕ => (intervalPenalty r x z y : ℂ) ^ n) atTop
      (𝓝 (if InCubeInterval x z y then 1 else 0)) := by
  let p (j : Fin d) := if x j = y j ∧ z j ≠ x j then (r j) ^ 2 else 1
  have sqBound (j : Fin d) : (r j) ^ 2 < 1 := by
    have h : 0 < (1 - r j) * (1 + r j) :=
      mul_pos (sub_pos.mpr (contract j)) (by linarith [positive j])
    nlinarith
  by_cases inside : InCubeInterval x z y
  · have direct : intervalPenalty r x z y = 1 := by
      apply Finset.prod_eq_one
      intro j _
      apply ite_eq_right
      rintro ⟨same, different⟩
      exact (inside j).elim different (fun h => different (h.trans same.symm))
    simp only [direct, Complex.ofReal_one, one_pow, ite_eq_left inside]
    exact tendsto_const_nhds
  · have off : ∃ j, x j = y j ∧ z j ≠ x j := by
      by_contra! every
      apply inside
      intro j
      by_contra! none
      have same : x j = y j := by
        cases hx : x j <;> cases hy : y j <;> cases hz : z j <;> simp_all
      exact none.1 (every j same)
    obtain ⟨j, hj⟩ := off
    have pPos (j : Fin d) : 0 < p j := by
      unfold p
      split
      · exact pow_pos (positive j) _
      · exact zero_lt_one
    have pLe (j : Fin d) : p j ≤ 1 := by
      unfold p
      split
      · exact (sqBound j).le
      · exact le_rfl
    have strict : intervalPenalty r x z y < 1 := by
      have products : (∏ k : Fin d, p k) < ∏ _ : Fin d, (1 : ℝ) :=
        Finset.prod_lt_prod₀ (fun k _ => pPos k) (fun k _ => pLe k)
          ⟨j, Finset.mem_univ _, by simpa only [p, ite_eq_left hj] using sqBound j⟩
      simpa [intervalPenalty, p] using products
    have nonnegative : 0 ≤ intervalPenalty r x z y :=
      Finset.prod_nonneg fun k _ => (pPos k).le
    have norm : ‖(intervalPenalty r x z y : ℂ)‖ < 1 := by
      rwa [Complex.norm_of_nonneg nonnegative]
    simpa only [ite_eq_right inside] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm

/-- The leading interval coefficient with its direct phase removed. -/
def intervalLeadingValue (phase : Matrix (Cube d) (Cube d) ℂ) (x y : Cube d) : ℂ :=
  (phase x y)⁻¹ * cubePhaseIntervalSum phase x y

/-- Dividing out the direct weight isolates exactly the paths in the interval. -/
theorem normalizedCompensatedCubePowerSquare_tendsto
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1) (x y : Cube d) :
    Tendsto (fun n : ℕ => compensatedCubePowerSquare phase r n x y /
      (cubePositiveKernel r x y) ^ n) atTop (𝓝 (intervalLeadingValue phase x y)) := by
  let B := cubePositiveKernel r
  let u (z : Cube d) := phase x z * phase z y
  let term (z : Cube d) (n : ℕ) := u z * (intervalPenalty r x z y : ℂ) ^ n
  let leading (z : Cube d) := u z * if InCubeInterval x z y then 1 else 0
  have sums : Tendsto (fun n : ℕ => ∑ z : Cube d, term z n) atTop
      (𝓝 (∑ z : Cube d, leading z)) :=
    tendsto_finsetSum Finset.univ (fun z _ => tendsto_const_nhds.mul
      (intervalPenalty_tendsto r positive contract x z y))
  have top (n : ℕ) : compensatedCubePowerSquare phase r n x y / B x y ^ n =
      (phase x y)⁻¹ * ∑ z : Cube d, term z n := by
    unfold compensatedCubePowerSquare phaseCompensatedClassSquare
    simp only [Matrix.map_apply, Matrix.hadamard_apply, Matrix.mul_apply]
    rw [mul_div_assoc, Finset.sum_div]
    apply congrArg ((phase x y)⁻¹ * ·)
    apply Finset.sum_congr rfl
    intro z _
    have ratio : (B x z ^ n * B z y ^ n) / B x y ^ n = (intervalPenalty r x z y : ℂ) ^ n := by
      rw [← mul_pow, cubePositiveKernel_via, mul_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero _ (cubePositiveKernel_ne_zero r positive x y))]
    calc
      _ = u z * ((B x z ^ n * B z y ^ n) / B x y ^ n) := by
        change (phase x z * B x z ^ n) * (phase z y * B z y ^ n) / B x y ^ n = _
        rw [← mul_div_assoc]
        unfold u
        ac_rfl
      _ = _ := by rw [ratio]
  have read : (∑ z : Cube d, leading z) = cubePhaseIntervalSum phase x y := by
    change (∑ z : Cube d, leading z) =
      ∑ z : Cube d with InCubeInterval x z y, phase x z * phase z y
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases inside : InCubeInterval x z y <;> simp [leading, u, inside]
  change Tendsto (fun n : ℕ => compensatedCubePowerSquare phase r n x y /
      B x y ^ n) atTop (𝓝 (intervalLeadingValue phase x y))
  simp only [top, intervalLeadingValue, ← read]
  exact tendsto_const_nhds.mul sums

private theorem intervalLeadingValue_eq_coefficient (phase : Matrix (Cube d) (Cube d) ℂ)
    (x y : Cube d) :
    intervalLeadingValue phase x y = (compensatedCubePathPolynomial phase x y).coeff
      (cubeWeightDistance (fun _ => 1) x y) := by
  simp only [intervalLeadingValue, compensatedCubePathPolynomial, Polynomial.coeff_C_mul]
  apply congrArg ((phase x y)⁻¹ * ·)
  exact (directedCubePathPolynomial_intervalCoeff (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (fun a b => phase a b) x y).symm

/-- If the phase has unit diagonal, the interval leading value on the diagonal is 1. -/
theorem intervalLeadingValue_diag (phase : Matrix (Cube d) (Cube d) ℂ)
    (diag : ∀ x, phase x x = 1) (x : Cube d) :
    intervalLeadingValue phase x x = 1 := by
  rw [intervalLeadingValue_eq_coefficient]
  have distance : cubeWeightDistance (fun _ => 1) x x = 0 := by simp [cubeWeightDistance]
  rw [distance]
  simp only [compensatedCubePathPolynomial, Polynomial.coeff_C_mul, diag, inv_one, one_mul]
  exact directedCubePathPolynomial_diag (fun _ => 1) (fun _ => Nat.zero_lt_one) phase diag x

/-- The leading interval value of an edge is two. -/
theorem intervalLeadingValue_edge (phase : Matrix (Cube d) (Cube d) ℂ)
    (diag : ∀ x, phase x x = 1) (live : ∀ x y, phase x y ≠ 0) (x y : Cube d)
    (j : Fin d) (diff : x j ≠ y j) (agree : ∀ i, i ≠ j → x i = y i) :
    intervalLeadingValue phase x y = 2 := by
  rw [intervalLeadingValue_eq_coefficient]
  simp only [compensatedCubePathPolynomial, Polynomial.coeff_C_mul,
    directedCubePathPolynomial_edgeCoeff _ (fun _ => Nat.zero_lt_one) _ diag _ _ j diff agree]
  calc
    _ = 2 * ((phase x y)⁻¹ * phase x y) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ (live x y), mul_one]

private theorem cubeTwoPow_le_of_interval_mul_le
    (f : Cube d → Cube d → ℝ)
    (diagonal : ∀ x, f x x = 1)
    (edge : ∀ (x y : Cube d) (j : Fin d), x j ≠ y j →
      (∀ i, i ≠ j → x i = y i) → f x y = 2)
    (multiply : ∀ (x z y : Cube d), InCubeInterval x z y → f x z * f z y ≤ f x y) :
    ∀ x y, 2 ^ (cubeDifferences x y).card ≤ f x y := by
  have h (n : ℕ) : ∀ x y, (cubeDifferences x y).card = n → 2 ^ n ≤ f x y := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hn
      by_cases equal : x = y
      · subst y
        have hz : n = 0 := by simpa [cubeDifferences] using hn.symm
        simp [hz, diagonal]
      obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
        by_contra! h
        exact equal (funext h)
      let z := Function.update x j (y j)
      have chosen : j ∈ cubeDifferences x y := mem_cubeDifferences.mpr hj
      have nonzero : 0 < n := hn ▸ Finset.card_pos.mpr ⟨j, chosen⟩
      have count : (cubeDifferences z y).card = n - 1 := by
        change (cubeDifferences (Function.update x j (y j)) y).card = n - 1
        rw [cubeDifferences_update, Finset.card_erase_of_mem chosen, hn]
      have within : InCubeInterval x z y := by
        intro i
        by_cases same : i = j
        · subst i
          exact Or.inr (by simp [z])
        · exact Or.inl (by simp [z, same])
      refine le_trans ?_ (multiply x z y within)
      rw [edge x z j (by simpa [z] using hj) (fun i hi => by simp [z, hi]),
        show n = (n - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih (n - 1) (by omega) z y count) (by norm_num)
  intro x y
  exact h _ x y rfl

/-- The modulus triangle inequalities at all sufficiently large compensated
powers determine the phases in the original product chart. -/
theorem cubePhase_flat_of_eventualPowerTriangle
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1)
    (diag : ∀ x, phase x x = 1) (unit : ∀ x y, ‖phase x y‖ = 1)
    (samples : ∀ᶠ n in atTop, ∀ x z y, InCubeInterval x z y →
      ‖compensatedCubePowerSquare phase r n x z‖ *
        ‖compensatedCubePowerSquare phase r n z y‖ ≤
      ‖compensatedCubePowerSquare phase r n x y‖ *
        ‖compensatedCubePowerSquare phase r n z z‖) :
    ∀ x y z, InCubeInterval x z y → phase x y = phase x z * phase z y := by
  let B := cubePositiveKernel r
  let F := compensatedCubePowerSquare phase r
  let lead x y := ‖intervalLeadingValue phase x y‖
  let normed (x y : Cube d) (n : ℕ) := ‖F n x y / B x y ^ n‖
  have limits (x y : Cube d) : Tendsto (normed x y) atTop (𝓝 (lead x y)) :=
    (normalizedCompensatedCubePowerSquare_tendsto phase r positive contract x y).norm
  have diagLead (x : Cube d) : lead x x = 1 := by
    simp [lead, intervalLeadingValue_diag phase diag]
  have live (x y : Cube d) : phase x y ≠ 0 := by
    intro zero
    have h := unit x y
    rw [zero, norm_zero] at h
    exact zero_ne_one h
  have edgeLead (x y : Cube d) (j : Fin d) (diff : x j ≠ y j)
      (agree : ∀ i, i ≠ j → x i = y i) : lead x y = 2 := by
    simp [lead, intervalLeadingValue_edge phase diag live x y j diff agree]
  have multiply (x z y : Cube d) (inside : InCubeInterval x z y) :
      lead x z * lead z y ≤ lead x y := by
    have base : B x z * B z y = B x y :=
      cubeCoordinateProduct_between (fun i => (r i : ℂ)) inside
    have zz : B z z = 1 := by simp [B, cubePositiveKernel, cubeCoordinateProduct]
    have evidence : ∀ᶠ n in atTop,
        normed x z n * normed z y n ≤ normed x y n * normed z z n := by
      filter_upwards [samples] with n h
      have den : ‖B x z ^ n‖ * ‖B z y ^ n‖ = ‖B x y ^ n‖ := by
        rw [← norm_mul, ← mul_pow, base]
      simpa only [normed, norm_div, div_mul_div_comm, den, zz, one_pow,
        norm_one, mul_one] using
        div_le_div_of_nonneg_right (h x z y inside) (norm_nonneg (B x y ^ n))
    have h := le_of_tendsto_of_tendsto ((limits x z).mul (limits z y))
      ((limits x y).mul (limits z z)) evidence
    simpa only [diagLead, mul_one] using h
  have read (x y : Cube d) : lead x y = ‖cubePhaseIntervalSum phase x y‖ := by
    simp [lead, intervalLeadingValue, unit]
  have cardinal (x y : Cube d) : ‖cubePhaseIntervalSum phase x y‖ =
      ((cubeInterval x y).card : ℝ) := by
    apply le_antisymm
    · unfold cubePhaseIntervalSum
      refine (norm_sum_le _ _).trans_eq ?_
      simp [unit]
    · rw [← read, cubeInterval_card, Nat.cast_pow, Nat.cast_ofNat]
      exact cubeTwoPow_le_of_interval_mul_le lead diagLead edgeLead multiply x y
  apply cubePhase_flat_of_maximalIntervalProduct (RingHom.id ℂ) phase diag unit
  intro x y
  change ‖cubePhaseIntervalSum phase x y * cubePhaseIntervalSum phase y x‖ = _
  rw [norm_mul, cardinal, cardinal, cubeInterval_symm y x, pow_two]

end SymPlGH.TwoSorted
