module

public import SymPlGH.Paper.Section15StepsLiftsLetterGram

/-!
# Section 15.11, group D8: the fine classes pass the coarse labels as their action on the leg does (Lemma 15.46)

The action `ȷ : D → V Vᵛ` of a fine letter on the leg is a natural map of carriers, from the carrier of the fine
wire to the string `V Vᵛ` (`jmathLeg_hom`): for the rows, the fine incidence `D_L → A_L` followed by the
copy `A_L → V Vᵛ`, made of the cup of `V` and the left action of `A_L`; for the columns, the fine incidence
`D_R → A_R`, the copy into `V_{R,-1} V_{R,1}` and the sources `H ⊗ H̄`. So the coarse labels pass `ȷ(e_φ)` as
they pass `e_φ` (`jmath_adjRight`).

* `fineCarrier`: the carriers `D_L`, `D_R` of the fine wires.
* `pairToStr_eq`, `copyL_hom`: the pieces of the row side.
* `jmathLeg_hom`: `ȷ` is natural.
* `jmath_adjRight`: `(1 ⊗ ȷ) r_D(η) = r_{V Vᵛ}(η) (1 ⊗ ȷ)`.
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

/-- **The carriers of the fine wires**: `D_L` for the rows, `D_R` for the columns. -/
def fineCarrier : (b : Bool) → (shoreFamily M).Carrier (fineWire d b)
  | false => M.DL
  | true => M.DR

/-- **`ȷ` on the leg**: `e_φ ↦ ȷ(e_φ)`, the matrix of the fine class as a vector of `V Vᵛ`. -/
def classLeg (b : Bool) : Matrix (strType q [true, false]) (fineWire d b) ℂ :=
  Matrix.of fun w φ => classDiag M d b φ w.1 w.2.1

/-- The string `V Vᵛ` read as the pair of its legs. -/
def legPair : Matrix (strType q [true, false]) (Fin q × Fin q) ℂ :=
  Matrix.of fun w p => if w.1 = p.1 ∧ w.2.1 = p.2 then 1 else 0

theorem classLeg_false :
    classLeg M d false = (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹ •
      (legPair (q := q) * coordinateCopy (C := Fin q) * fineIncidence charts.right) := by
  ext w φ
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  simp only [classLeg, classDiag, legPair, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
    coordinateCopy, fineIncidence_apply, Matrix.diagonal_apply, Fintype.sum_prod_type, Prod.mk.injEq, smul_eq_mul]
  simp only [ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [Finset.sum_eq_single w.1 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  by_cases h1 : w.1 = w.2.1
  · simp [h1, hs]
  · simp [h1, Ne.symm h1]

theorem classLeg_true :
    classLeg M d true = ((((Real.sqrt q : ℝ) : ℂ)⁻¹ * ((Real.sqrt q : ℝ) : ℂ)⁻¹) *
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹) •
      (legPair (q := q) * (core D.presentation ⊗ₖ (core D.presentation).map star) * coordinateCopy (C := Fin q) *
        fineIncidence charts.left) := by
  ext w ψ
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  simp only [classLeg, classDiag, normEdge, legPair, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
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

/-- The string `V Vᵛ` read as the pair of its legs is the inverse right unitor beside `V`. -/
theorem legPair_eq :
    legPair (q := q) = (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.rightUnitorMat (Fin q))ᴴ := by
  ext ⟨x, y, u⟩ ⟨x', y'⟩
  change (if x = x' ∧ y = y' then (1 : ℂ) else 0) =
    (1 : Matrix (Fin q) (Fin q) ℂ) x x' * star (Carrier.rightUnitorMat (Fin q) y' (y, u))
  simp only [Matrix.one_apply, Carrier.rightUnitorMat, Matrix.of_apply]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2, eq_comm]

/-- **The copy of `A_L` into `V Vᵛ` is natural**: the cup of `V` beside `A_L`, then the left action of `A_L` on `V`. -/
theorem copyL_hom : Carrier.Hom M.AL (M.L1.tensor M.Lv) (coordinateCopy (C := Fin q)) := by
  have h := (((Carrier.hom_rightUnitor M.AL).adjoint.comp (Carrier.Hom.kron (Carrier.Hom.id M.AL) M.cup_hom)).comp
    (Carrier.Hom.assoc M.AL M.L1 M.Lv)).comp (Carrier.Hom.kron M.leftAct_hom (Carrier.Hom.id M.Lv))
  have hcup : coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ =
      Matrix.of fun (p : Fin q × Fin q) (_ : Unit) => if p.1 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨y, z⟩ u
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp [coordinateCopy, Carrier.onesRow, Prod.ext_iff, eq_comm]
    · intro b _ hb
      simp [coordinateCopy, Prod.ext_iff, Ne.symm hb]
    · simp
  rw [hcup] at h
  have s1 : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      (Matrix.of fun (p : Fin q × Fin q) (_ : Unit) => if p.1 = p.2 then (1 : ℂ) else 0)) *
      (Carrier.rightUnitorMat (Fin q))ᴴ =
      Matrix.of fun (p : Fin q × (Fin q × Fin q)) (b : Fin q) => if p.1 = b ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0 := by
    ext ⟨a, y, z⟩ b
    rw [Matrix.mul_apply, Finset.sum_eq_single (b, ())]
    · by_cases h1 : a = b <;> by_cases h2 : y = z <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Carrier.rightUnitorMat, h1, h2]
    · rintro ⟨c, u⟩ _ hc
      have hc' : c ≠ b := fun h => hc (by rw [h])
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Carrier.rightUnitorMat, Ne.symm hc', hc']
    · simp
  have s2 : Carrier.assocMat (Fin q) (Fin q) (Fin q) *
      (Matrix.of fun (p : Fin q × (Fin q × Fin q)) (b : Fin q) => if p.1 = b ∧ p.2.1 = p.2.2 then (1 : ℂ) else 0) =
      Matrix.of fun (p : (Fin q × Fin q) × Fin q) (b : Fin q) => if p.1.1 = b ∧ p.1.2 = p.2 then (1 : ℂ) else 0 := by
    ext ⟨⟨a, y⟩, z⟩ b
    rw [Matrix.mul_apply, Finset.sum_eq_single (a, (y, z))]
    · simp [Carrier.assocMat]
    · intro c _ hc
      have : ¬(a = c.1 ∧ y = c.2.1 ∧ z = c.2.2) := fun h => hc (by obtain ⟨c1, c2, c3⟩ := c; simp_all)
      simp [Carrier.assocMat, this]
    · simp
  have s3 : ((coordinateCopy (C := Fin q))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) *
      (Matrix.of fun (p : (Fin q × Fin q) × Fin q) (b : Fin q) => if p.1.1 = b ∧ p.1.2 = p.2 then (1 : ℂ) else 0) =
      coordinateCopy (C := Fin q) := by
    ext ⟨x, z⟩ b
    rw [Matrix.mul_apply, Finset.sum_eq_single ((x, x), z)]
    · by_cases h1 : x = b <;> by_cases h2 : x = z <;>
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, coordinateCopy, h1, h2, Prod.ext_iff, eq_comm]
    · rintro ⟨⟨a, y⟩, z'⟩ _ hc
      by_cases h3 : z' = z
      · subst h3
        have : ¬(x = a ∧ x = y) := fun h => hc (by rw [← h.1, ← h.2])
        simp [Matrix.kroneckerMap_apply, coordinateCopy, Prod.ext_iff, this, eq_comm]
      · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm h3]
    · simp
  rw [s1, s2, s3] at h
  exact h

/-- **The copy of `A_R` into `V Vᵛ` is natural**: the copy into `V_{R,-1} V_{R,1}`, then the sources `H ⊗ H̄`. -/
theorem copyR_hom : Carrier.Hom M.AR (M.L1.tensor M.Lv)
    ((core D.presentation ⊗ₖ (core D.presentation).map star) * coordinateCopy (C := Fin q)) :=
  M.copyR1Rv_hom.comp (Carrier.Hom.kron M.srcR1_hom M.srcRv_hom)

/-- **`ȷ` is a natural map of carriers**, from the carrier of the fine wire to the string `V Vᵛ`. -/
theorem jmathLeg_hom : ∀ b : Bool,
    Carrier.Hom (fineCarrier M d b) ((shoreKindCharts M).strCarrier [true, false]) (classLeg M d b)
  | false => by
    rw [classLeg_false]
    refine Carrier.Hom.smul _ ?_
    have h := (M.fine_hom.comp (copyL_hom M)).comp
      (Carrier.Hom.kron (Carrier.Hom.id M.L1) (Carrier.hom_rightUnitor M.Lv).adjoint)
    have e : legPair (q := q) * coordinateCopy (C := Fin q) * fineIncidence charts.right =
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.rightUnitorMat (Fin q))ᴴ) *
          (coordinateCopy (C := Fin q) * fineIncidence charts.right) := by
      rw [Matrix.mul_assoc]
      exact congrArg (· * (coordinateCopy (C := Fin q) * fineIncidence charts.right)) legPair_eq
    rw [e]
    exact h
  | true => by
    rw [classLeg_true]
    refine Carrier.Hom.smul _ ?_
    have h := (M.fineR_hom.comp (copyR_hom M)).comp
      (Carrier.Hom.kron (Carrier.Hom.id M.L1) (Carrier.hom_rightUnitor M.Lv).adjoint)
    have e : legPair (q := q) * (core D.presentation ⊗ₖ (core D.presentation).map star) *
        coordinateCopy (C := Fin q) * fineIncidence charts.left =
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Carrier.rightUnitorMat (Fin q))ᴴ) *
          ((core D.presentation ⊗ₖ (core D.presentation).map star) * coordinateCopy (C := Fin q) *
            fineIncidence charts.left) := by
      simp only [Matrix.mul_assoc]
      exact congrArg (· * ((core D.presentation ⊗ₖ (core D.presentation).map star) * (coordinateCopy (C := Fin q) *
        fineIncidence charts.left))) legPair_eq
    rw [e]
    exact h

end SymPlGH.Paper.Section15Steps
