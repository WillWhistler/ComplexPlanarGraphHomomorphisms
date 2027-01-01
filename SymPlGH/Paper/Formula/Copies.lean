module

public import SymPlGH.Paper.Formula.Factor
public import SymPlGH.Paper.Formula.Transport
public import SymPlGH.Structure.Sheet.Labels
public import SymPlGH.Structure.Lift.Copies
public import SymPlGH.Structure.Lift.ProfileLevels

/-!
# Moments of the original edge against moments of the lift

Theorem 4.1. The lift `D` repeats each colour `x` of the purified
edge `B` with a multiplicity depending only on the level `l_x` and divides
the entries by positive bases; `D = copyTable B E E' w w'`. Fix a
presentation of `D` and choose one copy `ι x` of each colour.

* Copies of one colour carry the same labels and phases, and proportional
  colours of `B` carry the same labels, with phases in the ratio of the twin
  phase `ξ_x` of Theorem 20.2 (`rowPhase`).
* For a weight `u_x` depending only on the level, the moments of the phases
  `θ_{ι x} u_x` over the colours of `B` are `r(d)` times the moments of the
  lift over its colours, with `r(d)` independent of the class
  (`exists_momentRatio`). This uses the profile law (2) and the choice of
  the power `k`, and holds even where both sides vanish.

Everything is stated on the rows; the columns are the rows of the transpose
(`copyTable_transpose`, `GridPresentation.transpose`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Formula

open SymPlGH.Structure
open scoped BigOperators ComplexConjugate

variable {l r m n : ℕ}

/-- The twin phase of a row proportional to its representative by `μ` is the
phase of `μ`. -/
theorem rowPhase_eq_of_ratio (B : Fin l → Fin r → ℂ) (x : Fin l) {μ : ℂ}
    (rows : ∀ y, B x y = μ * B (rowRep B x) y) (level : 0 < rowLevel B (rowRep B x)) :
    rowPhase B x = μ * ((‖μ‖⁻¹ : ℝ) : ℂ) := by
  set ρ := rowRep B x
  have ratio : rowRatio B x ρ = μ := by
    unfold rowRatio rowLevel
    have num : (∑ y, B x y * conj (B ρ y)) = μ * ((∑ y, Complex.normSq (B ρ y) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [rows y, mul_assoc, Complex.mul_conj]
    rw [num, mul_div_assoc, div_self (show ((∑ y, Complex.normSq (B ρ y) : ℝ) : ℂ) ≠ 0 by
      exact_mod_cast level.ne'), mul_one]
  have lev : rowLevel B x = Complex.normSq μ * rowLevel B ρ := by
    unfold rowLevel
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [rows y, map_mul]
  have root : Real.sqrt (rowLevel B ρ / rowLevel B x) = ‖μ‖⁻¹ := by
    rw [lev, div_mul_cancel_right₀ level.ne', Complex.normSq_eq_norm_sq, Real.sqrt_inv,
      Real.sqrt_sq (norm_nonneg _)]
  unfold rowPhase
  rw [ratio, root]

section Presentation

variable {A : Fin l → Fin r → ℂ} (G : GridPresentation A)

/-- Proportional rows of a presented table carry the same labels, and their
phases are in the ratio of the rows. -/
theorem presentation_labels_of_proportional (hr : 0 < r) {x x' : Fin l} {c : ℂ}
    (hrow : ∀ y, A x y = c * A x' y) :
    G.leftCore x = G.leftCore x' ∧ G.leftWord x = G.leftWord x' ∧
      G.leftPhase x = c * G.leftPhase x' := by
  have hc : c ≠ 0 := by
    intro h0
    have h := hrow ⟨0, hr⟩
    rw [h0, zero_mul, G.entry] at h
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero G.scale_ne_zero
      ((G.leftPhase_torsion x).isUnit.ne_zero))
      ((G.rightPhase_torsion _).isUnit.ne_zero)) (G.core_ne_zero _ _))
      (wordFactor_ne_zero G.axis_ne_zero _ _)) h
  obtain ⟨hcore, hword⟩ := (G.rowsProportional_iff x x').mp ⟨c, hc, hrow⟩
  refine ⟨hcore, hword, ?_⟩
  have h := hrow ⟨0, hr⟩
  rw [G.entry, G.entry, hcore, hword] at h
  have hne : G.scale * G.rightPhase ⟨0, hr⟩ * G.core (G.leftCore x') (G.rightCore ⟨0, hr⟩) *
      wordFactor G.axis (G.leftWord x') (G.rightWord ⟨0, hr⟩) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero G.scale_ne_zero
      ((G.rightPhase_torsion _).isUnit.ne_zero)) (G.core_ne_zero _ _))
      (wordFactor_ne_zero G.axis_ne_zero _ _)
  apply mul_right_cancel₀ hne
  linear_combination h

end Presentation

section Lift

variable (B : Fin l → Fin r → ℂ) (E : Fin m → Fin l) (E' : Fin n → Fin r)
  (w : Fin l → ℂ) (w' : Fin r → ℂ) (G : GridPresentation (copyTable B E E' w w'))

/-- Copies of one colour carry the same labels and phases. -/
theorem copy_labels (hn : 0 < n) {i i' : Fin m} (h : E i = E i') :
    G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i' ∧
      G.leftPhase i = G.leftPhase i' := by
  have := presentation_labels_of_proportional G hn (x := i) (x' := i') (c := 1) (fun j => by
      simp only [copyTable, h, one_mul])
  simpa using this

/-- Twins of the purified edge carry the same labels on their copies, with
phases in the ratio of the twin phase. -/
theorem twin_labels (hr : 0 < r) (live : ∀ x y, B x y ≠ 0) (onto' : Function.Surjective E')
    (t : Fin l → ℝ) (ht : ∀ x, 0 < t x) (hw : ∀ x, w x = (t x : ℂ))
    {i i' : Fin m} (h : E i' = rowRep B (E i)) :
    G.leftCore i = G.leftCore i' ∧ G.leftWord i = G.leftWord i' ∧
      G.leftPhase i = rowPhase B (E i) * G.leftPhase i' := by
  obtain ⟨μ, hμ, rows⟩ := rowsProportional_rowRep B (E i)
  have hn : 0 < n := by
    obtain ⟨j, -⟩ := onto' ⟨0, hr⟩
    exact Fin.pos j
  have hrow : ∀ j, copyTable B E E' w w' i j =
      (μ * (t (E i) / t (E i') : ℝ)) * copyTable B E E' w w' i' j := by
    intro j
    simp only [copyTable, hw, h]
    rw [rows]
    have : (t (rowRep B (E i)) : ℂ) ≠ 0 := by exact_mod_cast (ht _).ne'
    push_cast
    field_simp
  obtain ⟨hc, hwd, hp⟩ := presentation_labels_of_proportional G hn hrow
  refine ⟨hc, hwd, ?_⟩
  have level : 0 < rowLevel B (rowRep B (E i)) := rowLevel_pos live hr _
  rw [rowPhase_eq_of_ratio B (E i) rows level, hp]
  have n1 := IsOfFinOrder.norm_eq_one (G.leftPhase_torsion i)
  have n2 := IsOfFinOrder.norm_eq_one (G.leftPhase_torsion i')
  have hnorm := congrArg norm hp
  rw [n1, norm_mul, norm_mul, n2, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (ht _) (ht _))] at hnorm
  have hμn : ‖μ‖ ≠ 0 := norm_ne_zero_iff.mpr hμ
  have : t (E i) / t (E i') = ‖μ‖⁻¹ := by
    exact (eq_inv_of_mul_eq_one_right hnorm.symm)
  rw [this]

end Lift

end SymPlGH.Paper.Formula
