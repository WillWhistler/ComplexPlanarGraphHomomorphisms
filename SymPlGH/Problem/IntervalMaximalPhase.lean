module

public import SymPlGH.Problem.Directed.DirectedCubePhase
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Order.Filter.AtTopBot.BigOperators
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.Variable
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.WithTopology

/-!
# Maximal interval coefficients force phase composition

A maximal modulus for the product of the two directed interval
coefficients forces equality in each triangle bound. Every interval
summand then coincides with its endpoint summand.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

private theorem complex_eq_one_of_re_norm {z : ℂ} (hr : z.re = 1) (hn : ‖z‖ = 1) : z = 1 := by
  have sq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  have hi : z.im = 0 := by
    rw [Complex.normSq_apply, hr, one_mul] at sq
    nlinarith
  apply Complex.ext
  · simpa using hr
  · simpa using hi

private theorem unitSummands_eq_of_maximalNorm {I : Type}
    (s : Finset I) (u : I → ℂ) (unit : ∀ i ∈ s, ‖u i‖ = 1)
    (maximal : ‖∑ i ∈ s, u i‖ = s.card)
    {x y : I} (hx : x ∈ s) (hy : y ∈ s) : u x = u y := by
  obtain ⟨phase, phaseUnit, phaseSum⟩ := Complex.exists_norm_eq_mul_self (∑ i ∈ s, u i)
  have total : ∑ i ∈ s, phase * u i = (s.card : ℂ) := by
    rw [← Finset.mul_sum, ← phaseSum, maximal]
    simp
  have realTotal : ∑ i ∈ s, (phase * u i).re = (s.card : ℝ) := by
    simpa only [Complex.re_sum, Complex.natCast_re] using congrArg Complex.re total
  have normOne (i : I) (hi : i ∈ s) : ‖phase * u i‖ = 1 := by
    rw [norm_mul, phaseUnit, unit i hi, one_mul]
  have realAtMost (i : I) (hi : i ∈ s) : (phase * u i).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (normOne i hi)
  have zeroGaps : ∑ i ∈ s, (1 - (phase * u i).re) = 0 := by
    rw [Finset.sum_sub_distrib, realTotal]
    simp
  have term (i : I) (hi : i ∈ s) : phase * u i = 1 := by
    have gap := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      sub_nonneg.mpr (realAtMost j hj))).mp zeroGaps i hi
    exact complex_eq_one_of_re_norm (sub_eq_zero.mp gap).symm (normOne i hi)
  have hphase : phase ≠ 0 := by
    intro h
    rw [h, norm_zero] at phaseUnit
    exact zero_ne_one phaseUnit
  exact mul_left_cancel₀ hphase ((term x hx).trans (term y hy).symm)

variable {d : ℕ}

/-- The finite Boolean interval between the two actual endpoints. -/
def cubeInterval (x y : Cube d) : Finset (Cube d) :=
  Finset.univ.filter (fun z => InCubeInterval x z y)

/-- A point lies in the cube interval exactly when it lies between the endpoints. -/
@[simp] theorem mem_cubeInterval {x z y : Cube d} :
    z ∈ cubeInterval x y ↔ InCubeInterval x z y := by
  simp [cubeInterval]

/-- The cube interval is symmetric. -/
theorem cubeInterval_symm (x y : Cube d) : cubeInterval y x = cubeInterval x y := by
  ext z
  simp only [mem_cubeInterval, InCubeInterval, or_comm]

/-- The leading interval sum of a directed phase matrix. -/
def cubePhaseIntervalSum {K : Type} [Field K] (Θ : Cube d → Cube d → K)
    (x y : Cube d) : K :=
  ∑ z ∈ cubeInterval x y, Θ x z * Θ z y

/-- The maximal product of opposite leading coefficients forces
literal composition at every intermediate point of the interval. -/
theorem cubePhase_flat_of_maximalIntervalProduct {K : Type} [Field K]
    (ι : K →+* ℂ) (Θ : Cube d → Cube d → K)
    (diag : ∀ x, Θ x x = 1) (unit : ∀ x y, ‖ι (Θ x y)‖ = 1)
    (maximal : ∀ x y, ‖ι (cubePhaseIntervalSum Θ x y * cubePhaseIntervalSum Θ y x)‖ =
      ((cubeInterval x y).card : ℝ) ^ 2) :
    ∀ x y z, InCubeInterval x z y → Θ x y = Θ x z * Θ z y := by
  have bound (x y : Cube d) : ‖ι (cubePhaseIntervalSum Θ x y)‖ ≤ (cubeInterval x y).card := by
    unfold cubePhaseIntervalSum
    rw [map_sum]
    refine (norm_sum_le _ _).trans_eq ?_
    simp [map_mul, unit]
  intro x y z inside
  have hx : x ∈ cubeInterval x y := mem_cubeInterval.mpr (fun _ => Or.inl rfl)
  have pos : 0 < ((cubeInterval x y).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx⟩)
  let u := ‖ι (cubePhaseIntervalSum Θ x y)‖
  let v := ‖ι (cubePhaseIntervalSum Θ y x)‖
  let n : ℝ := (cubeInterval x y).card
  have hreverse : v ≤ n := by
    simpa only [v, n, cubeInterval_symm x y] using bound y x
  have hmax : u * v = n ^ 2 := by
    simpa only [map_mul, norm_mul, u, v, n] using maximal x y
  have forwardMaximal : u = n := by
    apply le_antisymm (bound x y)
    apply le_of_not_gt
    intro strict
    have tooSmall : u * v < n * n :=
      (mul_le_mul_of_nonneg_left hreverse (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right strict pos)
    rw [hmax, pow_two] at tooSmall
    exact lt_irrefl _ tooSmall
  have same : ι (Θ x x * Θ x y) = ι (Θ x z * Θ z y) := by
    apply unitSummands_eq_of_maximalNorm (cubeInterval x y)
      (fun w => ι (Θ x w * Θ w y)) (fun w _ => by simp [map_mul, unit])
      _ hx (mem_cubeInterval.mpr inside)
    simpa only [cubePhaseIntervalSum, map_sum, u, n] using forwardMaximal
  apply ι.injective
  simpa only [diag, one_mul] using same

end SymPlGH.TwoSorted
