module

public import SymPlGH.Problem.GridMixtureWalsh
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Order.Filter.AtTopBot.ModEq

/-!
# Positive series sandwiches of grid character mixtures

An Ising factor weights the character mixture entrywise. Its
positive constant Walsh mode dominates after sufficiently many
series copies on both sides. The whole sandwich is a fixed graph
word in the modulus probe and the moment table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open Filter
open scoped Classical BigOperators Matrix Topology

variable {d : ℕ} {A : Type}

private def zeroMode (d : ℕ) : Cube d := fun _ => false

private theorem isingEigenvalue_lt_zeroMode (ρ : Fin d → ℝ)
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (j : Cube d) (different : j ≠ zeroMode d) :
    eigenvalue ρ j < eigenvalue ρ (zeroMode d) := by
  obtain ⟨i,enabled⟩ : ∃ i, j i = true := by
    by_contra! no
    apply different
    funext i
    cases hi : j i <;> simp_all [zeroMode]
  unfold eigenvalue
  refine Finset.prod_lt_prod₀ (fun k _ => ?_) (fun k _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · cases j k
    · simp only [Bool.false_eq_true,ite_false,one_mul]
      linarith [(strict k).1]
    · simp only [ite_true,neg_one_mul]
      linarith [(strict k).2]
  · cases j k
    · simp [zeroMode]
    · simp only [zeroMode,ite_true,neg_one_mul,Bool.false_eq_true,ite_false,one_mul]
      linarith [(strict k).1]
  · simp only [zeroMode,enabled,ite_true,neg_one_mul,Bool.false_eq_true,ite_false,one_mul]
    linarith [(strict i).1]

private theorem eventually_pos_walshGridKernel_of_leadingMode
    (spectrum γ : Cube d → ℝ)
    (positive : ∀ b, 0 < spectrum b)
    (smaller : ∀ b, b ≠ zeroMode d → spectrum b < spectrum (zeroMode d))
    (live : 0 < γ (zeroMode d)) :
    ∀ᶠ n : ℕ in atTop, ∀ x y, 0 <
      walshGridKernel (fun b => spectrum b ^ n * γ b * spectrum b ^ n) x y := by
  let top := zeroMode d
  let ratio (b : Cube d) := spectrum b / spectrum top
  let value (n : ℕ) (b : Cube d) := (ratio b ^ 2) ^ n * γ b
  have lead (n : ℕ) (b : Cube d) : spectrum top ^ (2*n) * value n b = spectrum b ^ n * γ b * spectrum b ^ n := by
    have scaling : spectrum top ^ (2*n) * (ratio b ^ 2) ^ n = spectrum b ^ (2*n) := by
      rw [← pow_mul,← mul_pow]
      congr 1
      change spectrum top * (spectrum b / spectrum top) = spectrum b
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ (spectrum b) (positive top).ne'
    change spectrum top ^ (2*n) * ((ratio b ^ 2) ^ n * γ b) = _
    rw [← mul_assoc, scaling,two_mul,pow_add]
    ring
  have scalarRead (n : ℕ) (x y : Cube d) :
      walshGridKernel (fun b => spectrum b ^ n * γ b * spectrum b ^ n) x y =
        spectrum top ^ (2*n) * walshGridKernel (value n) x y := by
    rw [walshGridKernel_apply,walshGridKernel_apply]
    simp_rw [← lead n]
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  have weightLimit (x y b : Cube d) :
      Tendsto (fun n => value n b * character b x * character b y) atTop
        (𝓝 (if b = top then γ top else 0)) := by
    by_cases isTop : b = top
    · subst b
      have chi (z : Cube d) : character top z = 1 := character_zero z
      have weightOne (n : ℕ) : value n top * character top x * character top y = γ top := by
        simp [value,ratio,(positive top).ne',chi]
      simp [weightOne]
    · have ratioLt : ratio b < 1 := (div_lt_one (positive top)).mpr (smaller b isTop)
      have ratioPos : 0 < ratio b := div_pos (positive b) (positive top)
      have limit : Tendsto (fun n : ℕ => (ratio b ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
          (pow_lt_one₀ ratioPos.le ratioLt (by norm_num))
      rw [ite_eq_right isTop]
      simpa only [value,zero_mul] using (((limit.mul_const (γ b)).mul_const
        (character b x)).mul_const (character b y))
  have kernelLimit (x y : Cube d) :
      Tendsto (fun n => walshGridKernel (value n) x y) atTop
        (𝓝 (((2 : ℝ) ^ d)⁻¹ * γ top)) := by
    have all := tendsto_finsetSum (s := (Finset.univ : Finset (Cube d))) (fun b _ => weightLimit x y b)
    simpa only [walshGridKernel_apply,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      using all.const_mul ((2 : ℝ) ^ d)⁻¹
  have pointwise (x y : Cube d) :
      ∀ᶠ n : ℕ in atTop, 0 < walshGridKernel (fun b => spectrum b ^ n * γ b * spectrum b ^ n) x y := by
    have limitPos : 0 < ((2 : ℝ) ^ d)⁻¹ * γ top :=
      mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) live
    filter_upwards [(kernelLimit x y).eventually (lt_mem_nhds limitPos)] with n hn
    rw [scalarRead]
    exact mul_pos (pow_pos (positive top) _) hn
  exact Filter.eventually_all.mpr (fun x => Filter.eventually_all.mpr (pointwise x))

/-- The positive series sandwich of grid moments. -/
def gridMomentSeriesSandwich (ρ : Fin d → ℝ) (active : Finset A)
    (mass : A → ℝ) (h : A → Cube d) (n : ℕ) : Matrix (Cube d) (Cube d) ℝ :=
  (Matrix.of (tensor ρ)) ^ n *
    (realGridCharacterMixture active mass h ⊙ Matrix.of (tensor ρ)) *
    (Matrix.of (tensor ρ)) ^ n

/-- The positive series sandwich of a grid moment is the Walsh kernel of the sandwiched spectrum. -/
theorem gridMomentSeriesSandwich_eq_walshGridKernel (ρ : Fin d → ℝ) (active : Finset A)
    (mass : A → ℝ) (h : A → Cube d) (n : ℕ) :
    gridMomentSeriesSandwich ρ active mass h n = walshGridKernel (fun b =>
      eigenvalue ρ b ^ n * windowedGridSpectrum ρ active mass h b * eigenvalue ρ b ^ n) := by
  rw [gridMomentSeriesSandwich,windowedGridMixture_eq_walshGridKernel,tensor_eq_walshGridKernel,
    walshGridKernel_pow,walshGridKernel_mul,walshGridKernel_mul]
  rfl

/-- The grid moment sandwich has uniform diagonal. -/
theorem gridMomentSeriesSandwich_diagonal_uniform (ρ : Fin d → ℝ) (active : Finset A)
    (mass : A → ℝ) (h : A → Cube d) (n : ℕ) (x y : Cube d) :
    gridMomentSeriesSandwich ρ active mass h n x x = gridMomentSeriesSandwich ρ active mass h n y y := by
  rw [gridMomentSeriesSandwich_eq_walshGridKernel]
  exact walshGridKernel_diagonal_uniform _ _ _

/-- The grid moment sandwich is symmetric. -/
theorem gridMomentSeriesSandwich_symmetric (ρ : Fin d → ℝ) (active : Finset A)
    (mass : A → ℝ) (h : A → Cube d) (n : ℕ) (x y : Cube d) :
    gridMomentSeriesSandwich ρ active mass h n x y = gridMomentSeriesSandwich ρ active mass h n y x := by
  rw [gridMomentSeriesSandwich_eq_walshGridKernel,walshGridKernel_apply,walshGridKernel_apply]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by ring

/-- A positive exponent yields a symmetric positive grid table with
constant positive diagonal, even if the original mixture has zero
row sums. -/
theorem exists_positiveGridMomentSeriesSandwich (ρ : Fin d → ℝ)
    (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (active : Finset A) (nonempty : active.Nonempty)
    (mass : A → ℝ) (live : ∀ a ∈ active, 0 < mass a) (h : A → Cube d) :
    ∃ n : ℕ, 0 < n ∧ ∀ x y, 0 < gridMomentSeriesSandwich ρ active mass h n x y := by
  have spectrumPositive := eigenvalue_pos (fun j => (strict j).1) (fun j => (strict j).2)
  have eventuallyPositive := eventually_pos_walshGridKernel_of_leadingMode (eigenvalue ρ)
    (windowedGridSpectrum ρ active mass h) spectrumPositive (isingEigenvalue_lt_zeroMode ρ strict)
    (windowedGridSpectrum_positive ρ strict active nonempty mass live h _)
  obtain ⟨n,positive,read⟩ := ((eventually_gt_atTop (0 : ℕ)).and eventuallyPositive).exists
  exact ⟨n,positive,by simpa only [gridMomentSeriesSandwich_eq_walshGridKernel] using read⟩

end SymPlGH.TwoSorted
