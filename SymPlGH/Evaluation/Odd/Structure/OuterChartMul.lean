module

public import SymPlGH.Evaluation.Odd.Structure.OuterChartUnit
public import SymPlGH.Evaluation.Odd.Structure.OuterHostAlgebra

/-!
# Composition in the chart `G_L` is `a^(1/2)` times the product of the S-host (Lemma 15.16)

Lemma 15.16 (composition reads, in the chart `G_L`, as `a^(1/2) m` with
`m := (μ_(D_L) ⊗ μ_(A_R))(I ⊗ T^* ⊗ I)`).

In the coordinates `|i⟩⟨j| ↔ e_i ⊗ e_j` of `End V`, composition is
`comp = (1 ⊗ λ)(1 ⊗ (cap ⊗ 1))(1 ⊗ assoc) assocᴴ` (`matrixLetterMul_eq`). The chart `G_L` is
`|S|^(1/2)` times the first chart `H_t B_y` of the flat S-form (`outerChartL_apply_eq`), whose
products are `H_t B_(J,s) H_t' B_(J,s') = θ H_t B_(J,s')` (`FlatForm.chartL_mul`), with `θ` the
conjugate of the transition coefficient read by `hostMul`. So
`G_L hostMul = a^(-1/2) comp (G_L ⊗ G_L)` (`outerChartL_mul_hostMul`), with `a^(1/2) = |S|^(1/2)`
the scale of the chart unit (`chartUnitScale_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Positions SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted SymPlGH.TwoSorted.MaskedDoubleHadamardForm
open scoped Kronecker ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- Applying the matrix letter product contracts the middle indices, scaled by the matrix letter
    scale. -/
theorem matrixLetterMul_mul_apply {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    (M : Matrix ((V × V) × (V × V)) W ℂ) (i k : V) (w : W) :
    (matrixLetterMul V * M) (i, k) w = matrixLetterScale V * ∑ j, M ((i, j), (j, k)) w := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [matrixLetterMul, of_apply, Fintype.sum_prod_type, ite_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
  simp only [ite_true]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

/-- The product of the S-host in coordinates: `(λ, y) (λ', y') ↦ conj T((y, λ'), (λ, y')) (λ, y')`. -/
theorem hostMul_apply (a l l' : S) (b y y' : I) :
    hostMul C F hadamard (a, b) ((l, y), (l', y')) =
      if a = l ∧ b = y' then star (transitS C F hadamard (y, l') (l, y')) else 0 := by
  simp only [hostMul, Structure.openedMul, of_apply, conjTranspose_apply, coordinateCopy]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single a (fun s _ hs => by simp [hs]) (by simp)]
    rw [Finset.sum_eq_single b (fun s _ hs => by simp [hs]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_
    by_cases e1 : l = a ∧ s = a
    · by_cases e2 : t = b ∧ y' = b
      · exact absurd ⟨e1.1.symm, e2.2.symm⟩ h
      · simp [e2]
    · simp [e1]

/-- The chart ratio equals the chart unit scale. -/
theorem chartRatio_eq_chartUnitScale : chartRatio I S = chartUnitScale I S := by
  have : Nonempty I := ⟨(Classical.arbitrary S).val⟩
  have h := hadamardClassScale_mul_self (D := I)
  have hs := hadamardClassScale_ne_zero' I
  have hq : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold chartRatio chartUnitScale
  field_simp
  rw [pow_two, h, mul_assoc, inv_mul_cancel₀ hq, mul_one]

/-- **Composition in the chart `G_L` is `a^(1/2)` times the product of the S-host** (Lemma 15.16):
`G_L hostMul = a^(-1/2) comp (G_L ⊗ G_L)`, with `comp` the composition of `End V` written through
the cap, the associators and the unitor, and `a^(1/2) = chartUnitScale I S = |S|^(1/2)`. -/
theorem outerChartL_mul_hostMul :
    outerChartL H (fineIncidence C) * hostMul C F hadamard =
      (chartUnitScale I S)⁻¹ • (((1 : Matrix I I ℂ) ⊗ₖ Carrier.leftUnitorMat I) *
        (((1 : Matrix I I ℂ) ⊗ₖ ((Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) ⊗ₖ
          (1 : Matrix I I ℂ))) *
          (((1 : Matrix I I ℂ) ⊗ₖ Carrier.assocMat I I I) * (Carrier.assocMat I I (I × I))ᴴ)) *
        (outerChartL H (fineIncidence C) ⊗ₖ outerChartL H (fineIncidence C))) := by
  have : Nonempty I := ⟨(Classical.arbitrary S).val⟩
  have hq : ((Real.sqrt (Fintype.card I) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hcomp : ((1 : Matrix I I ℂ) ⊗ₖ Carrier.leftUnitorMat I) *
        (((1 : Matrix I I ℂ) ⊗ₖ ((Carrier.onesRow I * (coordinateCopy (C := I))ᴴ) ⊗ₖ
          (1 : Matrix I I ℂ))) *
          (((1 : Matrix I I ℂ) ⊗ₖ Carrier.assocMat I I I) * (Carrier.assocMat I I (I × I))ᴴ)) =
      (matrixLetterScale I)⁻¹ • matrixLetterMul I := by
    rw [matrixLetterMul_eq, smul_smul, inv_mul_cancel₀ (by simp [matrixLetterScale, hq]), one_smul]
  rw [hcomp]
  set L := ((((Real.sqrt (Fintype.card I : ℝ))⁻¹ : ℝ) : ℂ) •
    H.submatrix (rowIndex C).symm C.column.symm) with hL
  ext ⟨i, k⟩ ⟨⟨l, y⟩, ⟨l', y'⟩⟩
  rw [Matrix.smul_apply, Matrix.smul_mul, Matrix.smul_apply, matrixLetterMul_mul_apply]
  simp only [kroneckerMap_apply, outerChartL_apply_eq C]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hostMul_apply, mul_ite, mul_zero]
  rw [Finset.sum_eq_single l (fun a _ ha => by simp [ha]) (by simp)]
  rw [Finset.sum_eq_single y' (fun b _ hb => by simp [hb]) (by simp)]
  simp only [and_self, ite_true, outerChartL_apply_eq C]
  have hsum : ∑ j, chartRatio I S * chartL L l (C.column y) (rowIndex C i) (rowIndex C j) *
      (chartRatio I S * chartL L l' (C.column y') (rowIndex C j) (rowIndex C k)) =
      chartRatio I S * chartRatio I S *
        (chartL L l (C.column y) * chartL L l' (C.column y')) (rowIndex C i) (rowIndex C k) := by
    rw [Matrix.mul_apply, Finset.mul_sum, ← (rowIndex C).sum_comp]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  rcases hy : C.column y with ⟨J, s⟩
  rcases hy' : C.column y' with ⟨J', s'⟩
  rw [(sFlat C F hadamard).chartL_mul, transitS_apply, hy, hy']
  simp only [FlatForm.transit]
  rw [chartRatio_eq_chartUnitScale]
  have hc : chartUnitScale I S ≠ 0 := by
    rw [chartUnitScale_eq C]
    have : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp ‹_›)
    exact_mod_cast (Real.sqrt_pos.mpr this).ne'
  have hm : matrixLetterScale I ≠ 0 := by simp [matrixLetterScale, hq]
  by_cases hJ : J = J'
  · subst hJ
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_conj]
    have e : (sFlat C F hadamard).expandCoeff l J s' l' s =
        (sFlat C F hadamard).expandCoeff l' J s l s' := by
      unfold FlatForm.expandCoeff; ring
    rw [e]
    field_simp
  · simp [hJ]

end SymPlGH.Evaluation.Odd
