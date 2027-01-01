module

public import SymPlGH.Paper.Section15StepsStringPassagesProofContract
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnCutRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnGlue

@[expose] public section

attribute [local simp] Function.swap
/-!
# Section 15.11, Lemma 15.38 (7g) on the other side: the contraction of the gluing map is natural

The two sides exchanged (Lemma 15.39): the contraction `d` of the gluing map of the mirror strings multiplies the last
letter of `S` by the first letter `A'` of the transfer wire and the first letter of `S'` by the second. The pointwise
products `V_(R,∓1) ⊗ A' → V_(R,∓1)`, `A' ⊗ V_(R,∓1) → V_(R,∓1)` are natural for both outer codes; hence `d` is a
natural map of carriers, and the cut of `S S'` returning to the place pulls back along it.

* `Lv_leftAct_homColumn`, `leg_leftAct_homColumn`: `A' ⊗ V_(R,1) → V_(R,1)` and `A' ⊗ b → b` are natural.
* `thetaContract_homColumn`, `glue_returning_dColumn`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Codes
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M

/-- **The pointwise product `A ⊗ Vᵛ → Vᵛ` is natural for both outer codes.** -/
theorem Lv_leftAct_homColumn : Carrier.Hom (M.AR.tensor M.Rv) M.Rv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPR, gramPR⟩ := charts.leftForm.chargedSourceTransport_support M.hadamard.transpose
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Rv_false, M.AR_false]
    have e := carrierPowerPassage_copyProduct _ normalPR gramPR
      ((period - 1) * 0) ((period - 1) * (period - 1))
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * (period - 1) = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.Rv_true, M.AR_true]
    have e := carrierPowerPassage_copyProduct charts.right.chargedPassage entR.normal entR.magic 0 (period - 1)
    dsimp only at e
    rw [zero_add] at e
    exact e

/-- **The pointwise product `A ⊗ b → b` of a leg is natural.** -/
theorem leg_leftAct_homColumn (b : Bool) :
    Carrier.Hom (M.AR.tensor ((KK).legCarrier b)) ((KK).legCarrier b) (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact Lv_leftAct_homColumn M
  · exact M.leftActR_hom


/-- **The product of the last letter by a function is natural.** -/
theorem lastMul_homColumn (b : Bool) : ∀ S₀ : List Bool,
    Carrier.Hom (((KK).strCarrier (S₀ ++ [b])).tensor M.AR) ((KK).strCarrier (S₀ ++ [b])) (lastMul (q := q) S₀ b)
  | [] => by
    have h := ((Carrier.Hom.adjoint (hom_strRightUnit ((KK).legCarrier b))).kron (Carrier.Hom.id M.AR)).comp
      ((leg_AL_rightActColumn M b).comp (hom_strRightUnit ((KK).legCarrier b)))
    let one : Matrix (Fin q × Unit) ((Fin q × Unit) × Fin q) ℂ :=
      Matrix.of fun x w => if x = w.1 ∧ x.1 = w.2 then 1 else 0
    have e0 : lastMul (q := q) [] b = one := rfl
    have e1 : one = strRightUnit (Fin q) * (coordinateCopy (C := Fin q))ᴴ *
        ((strRightUnit (Fin q))ᴴ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) := by
      ext ⟨x, u⟩ ⟨⟨x', u'⟩, a⟩
      cases u; cases u'
      simp only [one, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, strRightUnit, coordinateCopy,
        Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and,
        apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Fintype.univ_unit, Finset.sum_singleton, and_true, true_and]
      by_cases h1 : x = x' <;> by_cases h2 : x = a <;> simp_all <;> aesop
    rw [e0, e1]
    exact h
  | c :: S₀ => by
    have ih := lastMul_homColumn b S₀
    have h := (Carrier.Hom.adjoint (Carrier.Hom.assoc ((KK).legCarrier c) ((KK).strCarrier (S₀ ++ [b])) M.AR)).comp
      ((Carrier.Hom.id ((KK).legCarrier c)).kron ih)
    let cons : Matrix (Fin q × strType q (S₀ ++ [b])) ((Fin q × strType q (S₀ ++ [b])) × Fin q) ℂ :=
      Matrix.of fun x w => if x = w.1 ∧ (strAppendEquiv S₀ [b] x.2).2.1 = w.2 then 1 else 0
    have e0 : lastMul (q := q) (c :: S₀) b = cons := rfl
    have e1 : cons = ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ lastMul (q := q) S₀ b) *
        (Carrier.assocMat (Fin q) (strType q (S₀ ++ [b])) (Fin q))ᴴ := by
      ext ⟨x, y⟩ ⟨⟨x', y'⟩, a⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [cons, lastMul, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, Carrier.assocMat, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite,
        ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2] <;> aesop
    rw [e0, e1]
    exact h


/-- **The product of the first letter by a function is natural.** -/
theorem firstMul_homColumn (b' : Bool) (S₁ : List Bool) :
    Carrier.Hom (M.AR.tensor ((KK).strCarrier (b' :: S₁))) ((KK).strCarrier (b' :: S₁)) (firstMul (q := q) b' S₁) := by
  have h := (Carrier.Hom.assoc M.AR ((KK).legCarrier b') ((KK).strCarrier S₁)).comp
    ((leg_leftAct_homColumn M b').kron (Carrier.Hom.id ((KK).strCarrier S₁)))
  let first : Matrix (Fin q × strType q S₁) (Fin q × (Fin q × strType q S₁)) ℂ :=
    Matrix.of fun y w => if y = w.2 ∧ y.1 = w.1 then 1 else 0
  have e0 : firstMul (q := q) b' S₁ = first := rfl
  have e1 : first = ((coordinateCopy (C := Fin q))ᴴ ⊗ₖ (1 : Matrix (strType q S₁) (strType q S₁) ℂ)) *
      Carrier.assocMat (Fin q) (Fin q) (strType q S₁) := by
    ext ⟨x, y⟩ ⟨a, ⟨x', y'⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [first, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, coordinateCopy,
      Matrix.conjTranspose_apply, Carrier.assocMat, Fintype.sum_prod_type, Prod.mk.injEq, ite_and, mul_ite,
      ite_mul, mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> by_cases h3 : x = a <;> simp [h1, h2, h3] <;> aesop
  rw [e0, e1]
  exact h

variable (k : ℕ) (r : Fin k) (S₀ : List Bool) (b b' : Bool) (S₁ : List Bool)


theorem glueRegroup_homColumn :
    Carrier.Hom (glueCarrierColumn M S₀ b b' S₁)
      ((((KK).strCarrier (S₀ ++ [b])).tensor M.AR).tensor (M.AR.tensor ((KK).strCarrier (b' :: S₁))))
      (glueRegroup (q := q) S₀ b b' S₁) := by
  have h := ((Carrier.Hom.adjoint (Carrier.Hom.assoc ((KK).strCarrier (S₀ ++ [b])) (M.AR.tensor M.AR)
      ((KK).strCarrier (b' :: S₁)))).comp
    ((Carrier.Hom.id ((KK).strCarrier (S₀ ++ [b]))).kron
      (Carrier.Hom.adjoint (Carrier.Hom.assoc M.AR M.AR ((KK).strCarrier (b' :: S₁)))))).comp
    (Carrier.Hom.assoc ((KK).strCarrier (S₀ ++ [b])) M.AR (M.AR.tensor ((KK).strCarrier (b' :: S₁))))
  convert h using 1
  ext ⟨⟨x, a⟩, ⟨a', y⟩⟩ ⟨⟨x', ⟨a₁, a₂⟩⟩, y'⟩
  simp only [glueRegroup, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Carrier.assocMat, Prod.mk.injEq, ite_and, mul_ite, ite_mul,
    mul_one, one_mul, mul_zero, zero_mul, star_one, star_zero, apply_ite star, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  try (by_cases h1 : x = x' <;> by_cases h2 : a = a₁ <;> by_cases h3 : a' = a₂ <;> by_cases h4 : y = y' <;>
    simp [h1, h2, h3, h4] <;> aesop)

/-- **The contraction of the gluing map is a natural map of carriers.** -/
theorem thetaContract_homColumn :
    Carrier.Hom (glueCarrierColumn M S₀ b b' S₁) ((KK).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁)))
      (thetaContract (q := q) S₀ b b' S₁) := by
  rw [thetaContract_eq]
  exact (glueRegroup_homColumn M S₀ b b' S₁).comp
    (((lastMul_homColumn M b S₀).kron (firstMul_homColumn M b' S₁)).comp (appendMat_hom (KK) (S₀ ++ [b]) (b' :: S₁)))

/-- **(35a), the contraction**: `Q_{S S'} d = d R`. -/
theorem glue_returning_dColumn :
    returning (KK) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) ((S₀ ++ [b]) ++ (b' :: S₁)) *
        glueDColumn M k S₀ b b' S₁ = glueDColumn M k S₀ b b' S₁ * glueRColumn M k r S₀ b b' S₁ := by
  have hR := adjRight_carrierHom (listL k) (glueCarrierColumn M S₀ b b' S₁)
    ((KK).strCarrier ((S₀ ++ [b]) ++ (b' :: S₁))) _ (thetaContract_homColumn M S₀ b b' S₁)
    (placeOne (OF) (listL k) r charts.left.referenceClass)
  have hL : adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) *
        ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) =
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ thetaContract (q := q) S₀ b b' S₁) *
        adjLeft (OF) (listL k) (placeOne (OF) (listL k) r charts.left.referenceClass) := by
    simp only [adjLeft, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  change adjLeft (OF) (listL k) _ * adjRight (OF) (listL k) _ _ * glueDColumn M k S₀ b b' S₁ =
    glueDColumn M k S₀ b b' S₁ * (adjLeft (OF) (listL k) _ * adjRight (OF) (listL k) _ _)
  rw [glueDColumn, Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc]

end Corner

end SymPlGH.Paper.Section15Steps
