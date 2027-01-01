module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeZero
public import SymPlGH.Evaluation.Ordinary.ClassLineCharge
public import SymPlGH.Evaluation.Ordinary.ClassLineChargeLift
public import SymPlGH.Evaluation.Ordinary.ClassStarCodePass
public import SymPlGH.Evaluation.Ordinary.ClassEvenLineCharge

@[expose] public section

attribute [local simp] Function.swap

/-!
# Odd lines overlapping the reference field have trivial code charge

See Section 17. A
state that the code passes has the trivial charge (`statePasses_one_of_codePasses`), and the charge
of a nonzero state is unique (`statePasses_unique`). The normalised odd line `lineT r₀ r` is a
nonzero multiple of the presented odd line `j W(r)` (`lineT_eq_smul_lineOdd`), which the code passes
when the moments of `r` and of the reference residue `r₀` overlap
(`lineOdd_codePasses_of_overlap`); so its code charge is the identity (`lineCharge_eq_one`). The line
state depends on `r` only modulo the period of the lift, so the same holds at every odd `r` whose
residue overlaps (`lineCharge_eq_one_of_mod`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators

section Generic

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- A nonzero multiple of a state passes with the same charge. -/
theorem StatePasses.smul {Y : Word Unit} {t : cI D (codePK C) Y → ℂ} {σ : Equiv.Perm C.A}
    (h : StatePasses D C t σ) (k : ℂ) : StatePasses D C (fun y => k * t y) σ := by
  intro b y x'
  have := h b y x'
  calc ∑ k' : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
        cpair D (codePK C) Y (y, x') (k', y₀) * (C.P b)ᵀ k'.1 k'.2 * (k * t y₀)
      = k * ∑ k' : Fin n × Fin n, ∑ y₀ : cI D (codePK C) Y,
        cpair D (codePK C) Y (y, x') (k', y₀) * (C.P b)ᵀ k'.1 k'.2 * t y₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y₀ _ => by ring
    _ = _ := by rw [this]; ring

end Generic

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y))

/-- A unit vector of moments presents the reference field. -/
theorem liftPhi_unit {r₀ : ℕ} (hW₀ : ∃ a, liftMoment L a r₀ ≠ 0) :
    ∑ b, star (liftPhi L r₀ ((Real.sqrt (evenLineNorm L r₀) : ℝ) : ℂ) b) *
      liftPhi L r₀ ((Real.sqrt (evenLineNorm L r₀) : ℝ) : ℂ) b = 1 := by
  have hpos := evenLineNorm_pos L hW₀
  have hc : (((Real.sqrt (evenLineNorm L r₀) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  have h := phiNorm_liftPhi L r₀ hc
  unfold phiNorm at h
  rw [h]
  have hm : momentNorm L r₀ = star (((Real.sqrt (evenLineNorm L r₀) : ℝ) : ℂ)) *
      (((Real.sqrt (evenLineNorm L r₀) : ℝ) : ℂ)) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    unfold momentNorm evenLineNorm
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [hm]
  exact inv_mul_cancel₀ (mul_ne_zero (star_ne_zero.mpr hc) hc)

end Lift

end SymPlGH.Evaluation.Ordinary
