module

public import SymPlGH.Problem.Positive.PositivePowerCurvature
public import PlanarHom.WheatstoneLog

/-!
# Positive definiteness of squared-modulus power samples

The compensated samples approach the identity in the original cube
coordinates. The squared moduli are real symmetric and satisfy strict
diagonal dominance at all sufficiently large powers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open Filter Topology
open scoped Matrix Classical

variable {d : ℕ}

private theorem cubePositiveKernel_norm_lt_one (r : Fin d → ℝ) (positive : ∀ j, 0 < r j)
    (contract : ∀ j, r j < 1) {x y : Cube d} (hne : x ≠ y) :
    ‖cubePositiveKernel r x y‖ < 1 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra! h
    exact hne (funext h)
  let f (i : Fin d) := if x i = y i then (1 : ℝ) else r i
  have hf (i : Fin d) : 0 < f i := by
    dsimp [f]
    split_ifs
    · exact zero_lt_one
    · exact positive i
  have hle (i : Fin d) : f i ≤ 1 := by
    dsimp [f]
    split_ifs
    · exact le_rfl
    · exact (contract i).le
  have hlt : (∏ i, f i) < ∏ _ : Fin d, (1 : ℝ) :=
    Finset.prod_lt_prod₀ (fun i _ => hf i) (fun i _ => hle i)
      ⟨j, Finset.mem_univ _, by simpa [f, hj] using contract j⟩
  have hcoe : cubePositiveKernel r x y = ((∏ i, f i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod, cubePositiveKernel, cubeCoordinateProduct]
    apply Finset.prod_congr rfl
    intro i _
    by_cases eq : x i = y i <;> simp [f, eq]
  rw [hcoe, Complex.norm_of_nonneg (Finset.prod_nonneg fun i _ => (hf i).le)]
  simpa using hlt

/-- Individual compensated samples are Hermitian when the original
phase is Hermitian. -/
theorem compensatedCubePowerSquare_isHermitian
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (hermitian : phase.IsHermitian) (n : ℕ) :
    (compensatedCubePowerSquare phase r n).IsHermitian := by
  let L : Matrix (Cube d) (Cube d) ℂ := fun x y => cubePositiveKernel r x y ^ n
  have hL : L.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro x y
    change star (cubePositiveKernel r y x ^ n) = cubePositiveKernel r x y ^ n
    simp only [cubePositiveKernel, cubeCoordinateProduct, star_pow, star_prod]
    apply congrArg (fun x : ℂ => x ^ n)
    apply Finset.prod_congr rfl
    intro i _
    by_cases eq : y i = x i
    · rw [ite_eq_left eq, ite_eq_left eq.symm, star_one]
    · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq), Complex.star_def, Complex.conj_ofReal]
  have invPhase : (phase.map Inv.inv).IsHermitian :=
    hermitian.map Inv.inv (fun p => (star_inv₀ p).symm)
  have prod : (phase ⊙ L).IsHermitian := hermitian.hadamard hL
  have square : ((phase ⊙ L) * (phase ⊙ L)).IsHermitian := by
    rw [← pow_two]
    exact prod.pow 2
  exact invPhase.hadamard square

/-- Entrywise convergence to the identity before taking moduli. -/
theorem compensatedCubePowerSquare_tendsto_one
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1)
    (diag : ∀ x, phase x x = 1) (x y : Cube d) :
    Tendsto (fun n => compensatedCubePowerSquare phase r n x y) atTop
      (𝓝 ((1 : Matrix (Cube d) (Cube d) ℂ) x y)) := by
  have h := normalizedCompensatedCubePowerSquare_tendsto phase r positive contract x y
  by_cases eq : x = y
  · subst y
    have read : cubePositiveKernel r x x = 1 := by simp [cubePositiveKernel, cubeCoordinateProduct]
    simpa only [read, one_pow, div_one, intervalLeadingValue_diag phase diag,
      Matrix.one_apply_eq] using h
  · have grow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (cubePositiveKernel_norm_lt_one r positive contract eq)
    have mulLimit := h.mul grow
    rw [mul_zero] at mulLimit
    rw [Matrix.one_apply_ne eq]
    refine mulLimit.congr (fun n => ?_)
    apply div_mul_cancel₀
    exact pow_ne_zero _ (cubePositiveKernel_ne_zero r positive x y)

/-- A family of Hermitian matrices tending to the identity is eventually positive definite. -/
theorem eventually_posDef_of_tendsto_one
    {I : Type*} [Fintype I] [DecidableEq I] (A : ℕ → Matrix I I ℝ)
    (symmetric : ∀ n, (A n).IsHermitian)
    (limits : ∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 ((1 : Matrix I I ℝ) i j))) :
    ∀ᶠ n in atTop, (A n).PosDef := by
  have row (i : I) : ∀ᶠ n in atTop, ∑ j ∈ Finset.univ.erase i, ‖A n i j‖ < A n i i := by
    have off (j : I) (hj : j ∈ Finset.univ.erase i) :
        Tendsto (fun n => ‖A n i j‖) atTop (𝓝 0) := by
      have ne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simpa only [Matrix.one_apply_ne ne, norm_zero] using (limits i j).norm
    have rowLimit := tendsto_finsetSum (Finset.univ.erase i) off
    rw [Finset.sum_const_zero] at rowLimit
    exact rowLimit.eventually_lt (limits i i) (by simp)
  filter_upwards [Filter.eventually_all.mpr row] with n h
  exact PlanarHom.WheatstoneCoefficients.posDef_of_rowSum_lt_diagonal (symmetric n) h

/-- The nonnegative sample admits a positive-definite public
classification for every sufficiently large power. -/
theorem eventually_compensatedCubePowerModulusSquare_posDef
    (phase : Matrix (Cube d) (Cube d) ℂ) (r : Fin d → ℝ)
    (positive : ∀ j, 0 < r j) (contract : ∀ j, r j < 1)
    (diag : ∀ x, phase x x = 1) (hermitian : phase.IsHermitian) :
    ∀ᶠ n in atTop, Matrix.PosDef (fun x y =>
      ‖compensatedCubePowerSquare phase r n x y‖ ^ 2 : Matrix (Cube d) (Cube d) ℝ) := by
  apply eventually_posDef_of_tendsto_one
  · intro n
    apply Matrix.IsHermitian.ext
    intro x y
    have h := (compensatedCubePowerSquare_isHermitian phase r hermitian n).apply x y
    change star ((‖compensatedCubePowerSquare phase r n y x‖ : ℝ) ^ 2) =
      ‖compensatedCubePowerSquare phase r n x y‖ ^ 2
    rw [star_trivial, ← h, norm_star]
  · intro x y
    have h := ((compensatedCubePowerSquare_tendsto_one phase r positive contract diag x y).norm).pow 2
    by_cases xy : x = y
    · subst y
      simpa only [Matrix.one_apply_eq, norm_one, one_pow] using h
    · simpa only [Matrix.one_apply_ne xy, norm_zero, zero_pow (Nat.succ_ne_zero 1)] using h

end SymPlGH.TwoSorted
