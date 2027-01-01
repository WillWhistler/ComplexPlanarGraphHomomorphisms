module

public import SymPlGH.Paper.Section15StepsLiftsLetterHom
public import SymPlGH.Paper.Section15DualLegCharts

/-!
# Lemma 15.17(a), the dual leg: the fine classes pass the coarse labels as their action on the dual leg does

At the charts `dualLegCharts M` of the shore with the dual leg in the place of the leg, the leg is `Vᵛ` and its dual
is `V`, and the string `Vᵛ V` of the letters `[true, false]` carries the passages of `Vᵛ ⊗ V`. A fine class acts on
the dual leg by the transpose of its matrix on `V`, so the action `ȷ′ : D → Vᵛ V` of a fine letter is the transpose
of `ȷ` (`classLegK'`). It is a natural map of carriers (`jmathLeg_homK'`): for the rows, the fine incidence
`D_L → A_L` followed by the copy `A_L → Vᵛ V`, made of the cup `1 → Vᵛ V` of the dual leg (the adjoint of the cap of
`V`) and the right action of `A_L` on `V`; for the columns, the fine incidence `D_R → A_R`, the copy into
`V_{R,1} V_{R,-1}` and the sources `H̄ ⊗ H`.

* `copyLK'_hom`, `copyRK'_hom`: the two copies into `Vᵛ V`;
* `classLegK'_false`, `classLegK'_true`: `ȷ′` in these terms;
* `jmathLeg_homK'`: `ȷ′` is natural.

Paper: Lemma 15.17(a); Lemma 15.46.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)

/-- **`ȷ′` on the dual leg**: `e_φ ↦ ȷ′(e_φ)`, the transpose of the matrix of the fine class as a vector of `Vᵛ V`. -/
def classLegK' (b : Bool) : Matrix (strType q [true, false]) (fineWire d b) ℂ :=
  Matrix.of fun w φ => classDiag M d b φ w.2.1 w.1

/-- **The copy of `A_L` into `Vᵛ V` is natural**: the cup `1 → Vᵛ V` of the dual leg beside `A_L`, then the right
action of `A_L` on `V`. -/
theorem copyLK'_hom : Carrier.Hom M.AL (M.Lv.tensor M.L1) (coordinateCopy (C := Fin q)) := by
  have h := (((Carrier.hom_unitor M.AL).adjoint.comp (Carrier.Hom.kron M.cap_hom.adjoint (Carrier.Hom.id M.AL))).comp
    (Carrier.Hom.assoc M.Lv M.L1 M.AL).adjoint).comp (Carrier.Hom.kron (Carrier.Hom.id M.Lv) M.rightAct_hom)
  convert h using 1
  ext ⟨x, y⟩ a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, coordinateCopy, Carrier.assocMat, Carrier.leftUnitorMat, Carrier.onesRow, Matrix.of_apply,
    Prod.mk.injEq, star_one, star_zero, apply_ite star, ite_and, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel, Finset.univ_unique, Finset.sum_singleton]
  by_cases h1 : x = a <;> by_cases h2 : y = a <;> simp [h1, h2, eq_comm]

/-- **The copy of `A_R` into `Vᵛ V` is natural**: the copy into `V_{R,1} V_{R,-1}`, then the sources `H̄ ⊗ H`. -/
theorem copyRK'_hom : Carrier.Hom M.AR (M.Lv.tensor M.L1)
    (((core D.presentation).map star ⊗ₖ core D.presentation) * coordinateCopy (C := Fin q)) :=
  M.copyRvR1_hom.comp (Carrier.Hom.kron M.srcRv_hom M.srcR1_hom)

theorem classLegK'_false :
    classLegK' M d false = (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹ •
      (legPair (q := q) * coordinateCopy (C := Fin q) * fineIncidence charts.right) := by
  have e : classLegK' M d false = classLeg M d false := by
    ext w φ
    simp only [classLegK', classLeg, classDiag, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : w.2.1 = w.1
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [e, classLeg_false]

theorem classLegK'_true :
    classLegK' M d true = ((((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹) *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹) •
      (legPair (q := q) * ((core D.presentation).map star ⊗ₖ core D.presentation) * coordinateCopy (C := Fin q) *
        fineIncidence charts.left) := by
  ext w ψ
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≠ 0 := by
    have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  simp only [classLegK', classDiag, normEdge, legPair, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    coordinateCopy, fineIncidence_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Fintype.sum_prod_type, Prod.mk.injEq, smul_eq_mul, ite_and, ite_mul, mul_ite, one_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel, star_mul', Matrix.star_apply]
  have hr : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · field_simp
  · simp

/-- **`ȷ′` is a natural map of carriers**, from the carrier of the fine wire to the string `Vᵛ V` of the charts with
the dual leg in the place of the leg. -/
theorem jmathLeg_homK' : ∀ b : Bool,
    Carrier.Hom (fineCarrier M d b) ((dualLegCharts M).strCarrier [true, false]) (classLegK' M d b)
  | false => by
    rw [classLegK'_false]
    refine Carrier.Hom.smul _ ?_
    have h := (M.fine_hom.comp (copyLK'_hom M)).comp
      (Carrier.Hom.kron (Carrier.Hom.id M.Lv) (Carrier.hom_rightUnitor M.L1).adjoint)
    have e : legPair (q := q) * coordinateCopy (C := Fin q) * fineIncidence charts.right =
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.rightUnitorMat (Fin q))ᴴ) *
          (coordinateCopy (C := Fin q) * fineIncidence charts.right) := by
      rw [Matrix.mul_assoc]
      exact congrArg (· * (coordinateCopy (C := Fin q) * fineIncidence charts.right)) legPair_eq
    rw [e]
    exact h
  | true => by
    rw [classLegK'_true]
    refine Carrier.Hom.smul _ ?_
    have h := (M.fineR_hom.comp (copyRK'_hom M)).comp
      (Carrier.Hom.kron (Carrier.Hom.id M.Lv) (Carrier.hom_rightUnitor M.L1).adjoint)
    have e : legPair (q := q) * ((core D.presentation).map star ⊗ₖ core D.presentation) *
        coordinateCopy (C := Fin q) * fineIncidence charts.left =
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.rightUnitorMat (Fin q))ᴴ) *
          (((core D.presentation).map star ⊗ₖ core D.presentation) * coordinateCopy (C := Fin q) *
            fineIncidence charts.left) := by
      simp only [Matrix.mul_assoc]
      exact congrArg (· * (((core D.presentation).map star ⊗ₖ core D.presentation) * (coordinateCopy (C := Fin q) *
        fineIncidence charts.left))) legPair_eq
    rw [e]
    exact h

end SymPlGH.Paper.Section15Steps
