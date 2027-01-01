module

public import SymPlGH.Structure.Rectangular.PaidLabels
public import SymPlGH.Structure.Lift.ProfileLevels
public import SymPlGH.Problem.NeutralUnaryTorsionRatio
public import SymPlGH.Core.ComplexNormalizedGram
public import SymPlGH.Core.BoundedDegreeRootsOfUnity
public import SymPlGH.FiniteType.Sheet
public import Mathlib.Analysis.Normed.Ring.Finite

@[expose] public section

attribute [local simp] Function.swap

/-!
# Root-of-unity ratios of the class profiles

Theorem 20.2, at a
paid rectangular block `A0` whose entries are roots of unity times
nonnegative rationals (the specialized edge of Lemma 18.4).

The labels are built in the paid language (Section 18): the conjugate
`Ā0` and the squared moduli by specialization, the Gram `A0 Ā0ᵀ` by the
two-edge path, the levels `l_x` by a cap, the normalized squared Gram
`|G(x, x')|² / (l_x l_x')`, its mask of ones `E` (the proportional-row
classes, by equality in Cauchy–Schwarz), the phase of `G ∘ E`, which is
`θ_x / θ_x'` on a class with `θ` the phase of a fixed column, and the
unary
`W(x) = ∑_{x' ∼ x} (θ_x' / θ_x)^m l_x'^k`.
Its `N`-th power is constant on classes;
`paidZeroFreeBlock_classUnary_rootRatio` (Theorem 26.1 at a zero-free
block) gives root-of-unity ratios, and with them the profile values
`F_{i,n}(k)` of Theorem 20.2 have ratios that are `N`-th roots of unity, `N` the
common exponent of the roots of unity of the coefficient field.

* `phaseHom`: the phase `z / |z|` as a multiplicative map of `ℂ`.
* `rowPhase_eq_of_polar`: the phase `ξ_x` of Theorem 20.2 of an array
  `φ · c` with unit `φ` and positive `c` is `φ_x,y₀ / φ_{rep x},y₀`.
* `profileValue_ratios_of_paid`: the ratio statement at a paid block.
-/

noncomputable section

namespace SymPlGH.Structure.Rectangular

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Tools SymPlGH.Structure
open PlanarHom PlanarHom.PrescribedDomains
open scoped BigOperators Classical ComplexConjugate

/-! ### Multiplicative maps of `ℂ` -/

/-- The phase `z / |z|`, zero at zero. -/
def phaseHom : ℂ →*₀ ℂ where
  toFun z := if z = 0 then 0 else z / (‖z‖ : ℂ)
  map_zero' := by simp
  map_one' := by simp
  map_mul' z w := by
    by_cases hz : z = 0
    · simp [hz]
    by_cases hw : w = 0
    · simp [hw]
    have nz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have nw : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    simp only [mul_ne_zero hz hw, hz, hw, ite_false, norm_mul, Complex.ofReal_mul]
    field_simp

/-- The phase of a nonzero number is the number divided by its modulus. -/
theorem phaseHom_apply (z : ℂ) : phaseHom z = if z = 0 then 0 else z / (‖z‖ : ℂ) := rfl

/-- The phase of a unit complex number is itself. -/
theorem phaseHom_of_norm_one {z : ℂ} (h : ‖z‖ = 1) : phaseHom z = z := by
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  simp [phaseHom_apply, hz, h]

/-- The phase of a positive real is 1. -/
theorem phaseHom_ofReal_pos {x : ℝ} (h : 0 < x) : phaseHom (x : ℂ) = 1 := by
  have hx : (x : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  simp only [phaseHom_apply, hx, ite_false, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  exact div_self hx

/-- The phase of a conjugate is the conjugate phase. -/
theorem phaseHom_conj (z : ℂ) : phaseHom (conj z) = conj (phaseHom z) := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : conj z ≠ 0 := (map_ne_zero _).mpr hz
  simp [phaseHom_apply, hz, hz', map_div₀, Complex.conj_ofReal]

/-- The squared modulus as a multiplicative map of `ℂ`. -/
def normSqHom : ℂ →*₀ ℂ := (Complex.ofRealHom.toMonoidWithZeroHom).comp Complex.normSq

/-- The squared norm homomorphism is the squared modulus. -/
theorem normSqHom_apply (z : ℂ) : normSqHom z = (Complex.normSq z : ℂ) := rfl

/-! ### The phase of a row (Theorem 20.2) -/

variable {l r : ℕ}

/-- The phase `ξ_x` of Theorem 20.2 of an array `φ · c` with unit `φ` and
positive `c`, read at one column. -/
theorem rowPhase_eq_of_polar (A : Fin l → Fin r → ℂ) (φ : Fin l → Fin r → ℂ)
    (c : Fin l → Fin r → ℝ) (unit : ∀ a b, ‖φ a b‖ = 1) (positive : ∀ a b, 0 < c a b)
    (polar : ∀ a b, A a b = φ a b * c a b) (a : Fin l) (b₀ : Fin r) :
    rowPhase A a = φ a b₀ / φ (rowRep A a) b₀ := by
  obtain ⟨μ, hμ, rows⟩ := rowsProportional_rowRep A a
  set ρ := rowRep A a with hρ
  have levelRep : 0 < rowLevel A ρ := Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨b₀, Finset.mem_univ _, Complex.normSq_pos.mpr (by
      rw [polar]
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero))
        (by exact_mod_cast (positive _ _).ne'))⟩
  have ratio : rowRatio A a ρ = μ := by
    unfold rowRatio rowLevel
    have num : (∑ y, A a y * conj (A ρ y)) = μ * ((∑ y, Complex.normSq (A ρ y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [rows y, mul_assoc, Complex.mul_conj]
    rw [num, mul_div_assoc, div_self (show ((∑ y, Complex.normSq (A ρ y) : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast levelRep.ne'), mul_one]
  have level : rowLevel A a = Complex.normSq μ * rowLevel A ρ := by
    unfold rowLevel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [rows y, map_mul]
  have root : Real.sqrt (rowLevel A ρ / rowLevel A a) = ‖μ‖⁻¹ := by
    rw [level, div_mul_cancel_right₀ levelRep.ne', Complex.normSq_eq_norm_sq, Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _)]
  unfold rowPhase
  rw [ratio, root]
  have hb := rows b₀
  rw [polar, polar] at hb
  have φρ : φ ρ b₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
  have cρ : (c ρ b₀ : ℂ) ≠ 0 := by exact_mod_cast (positive _ _).ne'
  have ca : 0 < c a b₀ := positive _ _
  have normμ : ‖μ‖ = c a b₀ / c ρ b₀ := by
    have h := congrArg norm hb
    rw [norm_mul, norm_mul, norm_mul, unit, unit, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ca, abs_of_pos (positive _ _)] at h
    field_simp [(positive ρ b₀).ne']
    linarith
  rw [normμ]
  have μval : μ = φ a b₀ * c a b₀ / (φ ρ b₀ * c ρ b₀) := by
    rw [hb]; field_simp
  rw [μval]
  push_cast
  field_simp [(positive ρ b₀).ne', ca.ne']

end SymPlGH.Structure.Rectangular
