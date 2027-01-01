module

public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.SharedPositiveIsingChart
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Full-rank positive samples in a fixed cube chart

Multiplying by increasing entrywise powers of a strict Ising table
suppresses every off-diagonal term. A positively supported,
invertible Liu–Meng table has one positive cube block and one
amplitude label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube tensor tensor_diag tensor_pos)
open PlanarHom.Structures
open Filter
open scoped Classical Topology Matrix

variable {d : ℕ}

private theorem positiveFullRankCubeSample_form
    (M : Matrix (Cube d) (Cube d) ℝ) (positive : ∀ x y, 0 < M x y)
    (fullRank : M.det ≠ 0) (classification : NonnegativeClass M) :
    ∃ (σ : Cube d ≃ Cube d) (ρ : Fin d → ℝ) (c : ℝ),
      0 < c ∧ (∀ i, 0 < ρ i) ∧ ∀ x y, M x y = c * tensor ρ (σ x) (σ y) := by
  obtain ⟨_, block, _, separates, localClass⟩ := classification
  let base : Cube d := fun _ => false
  have within (x : Cube d) : block x = block base := by
    by_contra different
    exact (positive x base).ne' (separates x base different)
  let e := (Equiv.subtypeUnivEquiv within).symm
  let componentInhabited : Nonempty {x // block x = block base} := ⟨⟨base, rfl⟩⟩
  obtain ⟨k, m, kPositive, a, τ, aPositive, τPositive, chart, read⟩ :=
    @allowedBlock_positive_of_diagonal_pos _ componentInhabited _ (localClass (block base))
      (fun x => positive x.val x.val)
  let f := e.trans chart
  have table (x y : Cube d) :
      M x y = a (f x).1 * a (f y).1 * tensor τ (f x).2 (f y).2 :=
    read (e x) (e y)
  let k0 : Fin k := ⟨0, kPositive⟩
  have amplitudeUnique (i j : Fin k) : i = j := by
    by_contra different
    let x := f.symm (i, fun _ => false)
    let y := f.symm (j, fun _ => false)
    have hx : f x = (i, fun _ => false) := f.apply_symm_apply _
    have hy : f y = (j, fun _ => false) := f.apply_symm_apply _
    have ne : y ≠ x := by
      intro same
      apply different
      exact congrArg Prod.fst (hx.symm.trans ((congrArg f same.symm).trans hy))
    have proportional : M x = (a i / a j) • M y := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, table, hx, hy]
      field_simp [(aPositive j).ne']
    have singular : (M.updateRow x ((a i / a j) • M y)).det = 0 := by
      rw [Matrix.det_updateRow_smul, Matrix.det_updateRow_eq_zero ne, mul_zero]
    rw [← proportional, Matrix.updateRow_eq_self] at singular
    exact fullRank singular
  let site : Cube d ≃ Cube m := f.trans {
    toFun := Prod.snd
    invFun := fun x => (k0, x)
    left_inv := fun (i, x) => Prod.ext (amplitudeUnique k0 i) rfl
    right_inv := fun _ => rfl
  }
  have dm : d = m := by
    apply (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
    simpa only [Cube, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Fintype.card_congr site
  subst m
  refine ⟨site, τ, a k0 * a k0, mul_pos (aPositive _) (aPositive _), τPositive, ?_⟩
  intro x y
  exact (table x y).trans (by rw [amplitudeUnique (f x).1 k0, amplitudeUnique (f y).1 k0]; rfl)

/-- If `M` has nonzero diagonal, then for all large `n` the entrywise product of `M` with the
    `n`-th power of the Ising tensor is nonsingular. -/
theorem exists_det_cutoff_strictIsingSamples
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (M : Matrix (Cube d) (Cube d) ℝ) (diagonal : ∀ x, M x x ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      (Matrix.of (fun x y => tensor ρ x y ^ n * M x y)).det ≠ 0 := by
  let sample (n : ℕ) : Matrix (Cube d) (Cube d) ℝ :=
    Matrix.of (fun x y => tensor ρ x y ^ n * M x y)
  let D := Matrix.diagonal (fun x => M x x)
  have converges : Tendsto sample atTop (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    by_cases same : x = y
    · subst y
      simp [sample, D]
    · have powers := tendsto_pow_atTop_nhds_zero_of_lt_one
        (tensor_pos (fun j => (strict j).1) x y).le (strictTensor_lt_one_of_ne ρ strict x y same)
      simpa [sample, D, Matrix.diagonal_apply_ne _ same] using
        powers.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => M x y) atTop (𝓝 (M x y)))
  have limitLive : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => diagonal i)
  have detContinuous : Continuous (Matrix.det : Matrix (Cube d) (Cube d) ℝ → ℝ) :=
    continuous_id.matrix_det
  exact eventually_atTop.mp ((detContinuous.tendsto D).comp converges |>.eventually_ne limitLive)

/-- Classification of every power sample in a strict physical chart
forces the original positive table to be a product in that chart. -/
theorem exists_tensor_of_fullRank_positiveLiuMengSamples
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (M : Matrix (Cube d) (Cube d) ℝ) (positive : ∀ x y, 0 < M x y)
    (classified : ∀ n : ℕ, NonnegativeClass (fun x y => tensor ρ x y ^ n * M x y)) :
    ∃ (τ : Fin d → ℝ) (c : ℝ),
      0 < c ∧ (∀ j, 0 < τ j) ∧ ∀ x y, M x y = c * tensor τ x y := by
  obtain ⟨cutoff, live⟩ := exists_det_cutoff_strictIsingSamples ρ strict M
    (fun x => (positive x x).ne')
  let base : Cube d := fun _ => false
  let c := M base base
  have cPositive : 0 < c := positive base base
  have samples (n : ℕ) (large : cutoff ≤ n) :
      ∃ (σ : Cube d ≃ Cube d) (τ : Fin d → ℝ),
        (∀ j, 0 < τ j) ∧ ∀ x y, tensor ρ x y ^ n * (M x y / c) = tensor τ (σ x) (σ y) := by
    let S : Matrix (Cube d) (Cube d) ℝ := Matrix.of (fun x y => tensor ρ x y ^ n * M x y)
    obtain ⟨σ, τ, scale, _, τPositive, read⟩ := positiveFullRankCubeSample_form S
      (fun x y => mul_pos (pow_pos (tensor_pos (fun j => (strict j).1) x y) _) (positive x y))
      (live n large) (classified n)
    have scaleEq : c = scale := by
      simpa [S, c] using read base base
    refine ⟨σ, τ, τPositive, fun x y => ?_⟩
    have eval := read x y
    change tensor ρ x y ^ n * M x y = scale * tensor τ (σ x) (σ y) at eval
    rw [← mul_div_assoc, eval, ← scaleEq, mul_comm, mul_div_cancel_right₀ _ cPositive.ne']
  obtain ⟨τ, τPositive, read⟩ :=
    exists_tensor_of_eventually_positiveIsingSamples ρ strict (fun x y => M x y / c) cutoff samples
  refine ⟨τ, c, cPositive, τPositive, fun x y => ?_⟩
  exact ((div_eq_iff cPositive.ne').mp (read x y)).trans (mul_comm _ _)

end SymPlGH.TwoSorted
