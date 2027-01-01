module

public import SymPlGH.Evaluation.Odd.Structure.OuterTransit
public import SymPlGH.Evaluation.Odd.Structure.OuterBlockTrace
public import SymPlGH.Evaluation.Odd.Structure.OuterEnd
public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws

/-!
# The chart `G_L` sends the unit of the host to `a^(1/2)` times the identity (Section 15)

Lemma 15.16 (`G_L(e_λ ⊗ e_y) := a^(1/2) P_λ Q_y`, the unit
`η ⊗ η` of `Z_R`; the sums of the `P_λ` and of the `Q_y` are the identity; `a := q / h_R`).

In the coordinates `|i⟩⟨j| ↔ e_i ⊗ e_j`, `G_L(1) = q^(-1/2) Σ_(λ, y) (J e_λ · H e_y) ⊗ conj(H e_y)`;
the fine incidence `J` has the row sums `h_R^(-1/2)` and `H H* = q`, so `G_L(1) = (q / h_R)^(1/2) I`
(`outerChartL_mul_onesCol`), and `(q / h_R)^(1/2) = |S|^(1/2) = a^(1/2)` (`chartUnitScale_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.TwoSorted
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) [Nonempty S]

/-- The scale of the chart unit: `q^(-1/2) h_R^(-1/2) q`. -/
abbrev chartUnitScale (I : Type) [Fintype I] (S : Finset I) : ℂ :=
  hadamardClassScale I * hadamardClassScale (Fin (Fintype.card I / S.card)) * (Fintype.card I : ℂ)

/-- **The chart sends the unit of `D_L ⊗ A_R` to a multiple of the identity of `V`.** -/
theorem outerChartL_mul_onesCol (had : H.IsHadamard) :
    outerChartL H (fineIncidence C) * onesCol (S × I) =
      chartUnitScale I S • (coordinateCopy (C := I) * (Carrier.onesRow I)ᴴ) := by
  ext ⟨i, j⟩ ⟨⟩
  rw [Matrix.smul_apply, copy_mul_onesRowAdj, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [outerChartL, onesCol, of_apply, mul_one, fineIncidence, submatrix_apply,
    hadamardClassIncidence, Equiv.refl_apply]
  have hJ : ∀ y, ∑ x : S, hadamardClassScale I * ((if (C.row i).2 = x then
      hadamardClassScale (Fin (Fintype.card I / S.card)) else 0) * H i y * star (H j y)) =
      hadamardClassScale I * (hadamardClassScale (Fin (Fintype.card I / S.card)) *
        H i y * star (H j y)) := by
    intro y
    rw [Finset.sum_eq_single (C.row i).2 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [Finset.sum_comm]
  simp only [hJ]
  rw [← Finset.mul_sum]
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  have hH := congrFun (congrFun had.mul_conjTranspose i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hH
  simp only [conjTranspose_apply] at hH
  rw [hH]
  split_ifs <;> simp [mul_comm, mul_left_comm]

include C in
/-- **The chart scale is `a^(1/2) = |S|^(1/2)`** (`|S| h_R = q`). -/
theorem chartUnitScale_eq : chartUnitScale I S = ((Real.sqrt S.card : ℝ) : ℂ) := by
  have hc := MaskedDoubleHadamardForm.card_mul_classCount C
  have hpos : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
  have hq : (Fintype.card I : ℝ) = S.card * ((Fintype.card I / S.card : ℕ) : ℝ) := by
    exact_mod_cast hc.symm
  have hI : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary S).1⟩
  have hhpos : 0 < ((Fintype.card I / S.card : ℕ) : ℝ) := by
    by_contra hn
    push Not at hn
    have h0 : ((Fintype.card I / S.card : ℕ) : ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hq
    linarith
  have r : (Real.sqrt (Fintype.card I))⁻¹ * (Real.sqrt ((Fintype.card I / S.card : ℕ) : ℝ))⁻¹ *
      (Fintype.card I : ℝ) = Real.sqrt S.card := by
    set h : ℝ := ((Fintype.card I / S.card : ℕ) : ℝ) with hhdef
    have hs := Real.sq_sqrt (le_of_lt hpos)
    have hh2 := Real.sq_sqrt (le_of_lt hhpos)
    have ha : 0 < Real.sqrt S.card := Real.sqrt_pos.mpr hpos
    have hb : 0 < Real.sqrt h := Real.sqrt_pos.mpr hhpos
    rw [hq, Real.sqrt_mul (le_of_lt hpos),
      show (S.card : ℝ) * h = (Real.sqrt S.card * Real.sqrt h) ^ 2 by rw [mul_pow, hs, hh2]]
    field_simp
  unfold chartUnitScale hadamardClassScale
  rw [Fintype.card_fin]
  exact_mod_cast r

end SymPlGH.Evaluation.Odd
