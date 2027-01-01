module

public import SymPlGH.Evaluation.Odd.Structure.AlgebraSuppR
public import SymPlGH.Evaluation.Odd.Structure.FineLeftAct
public import SymPlGH.Evaluation.Odd.Structure.OuterChartCurry
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostCurry
public import SymPlGH.Evaluation.Odd.Chains.CornerCurry
public import SymPlGH.Evaluation.Odd.Chains.EndLaws
public import SymPlGH.Evaluation.Odd.Structure.CornerActRestrict

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host is the product of the two actions (Lemma 15.16)

Lemma 15.16 (the chart `G_L(e_λ ⊗ e_y) := a^(1/2) P_λ Q_y`, `Q_y := U E_(yy) U^*`; the chart
`Φ_s(x ⊗ y) := π_L(x) π_R^(s)(y)`, whose opening is a unitary `F(A_L) ⊗_K F(A_R) → E_s` up to the same scalar),
Theorem 44.3.

At the matrices `M` of the left shore, on a joint old opening, with the action of `A_R` on `V` through `U`
(`j_W : A_R → V ⊗ Vᵛ`, `y ↦ U diag(y) U^*`, the named carrier map `hjW` of `AlgebraChartR`):

* `actA_hom`, `actR_hom`, `actComp_hom`: the class action of `D_L` on `V`, the action of `A_R` on `V` (the uncurry
  of `j_W` against the cap of `V`), and their composite action of `D_L ⊗ A_R` on `V`;
* `outerChartL_eq_curry`: **the chart `G_L` is `a^(1/2)` times the curry of the composite action**:
  `G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y` in matrices;
* `openedComp_eq`: the opened composite action read through the tensor comparison is the composite of the two opened
  actions;
* `chart_identity`: **the opened chart is the product of the curried actions**:
  `ζ F(G_L) E_L^* = a^(1/2) (j(λ_A) ⊗ j(λ_R)) μ`, `ζ` the tensor comparison of `F(D_L) ⊗ F(A_R)`, `μ` the
  composition of `W Wᵛ`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

section Matrices

variable {Y Z W' : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W'] [DecidableEq W']

/-- The curry of an action against the coordinate cup reads the action: `(act ⊗ 1) a (1 ⊗ cup) r^*` at
`((i, j), z)` is `act i (z, j)`. -/
theorem curryActMat_apply (act : Matrix Y (Z × Y) ℂ) (i j : Y) (z : Z) :
    ((act ⊗ₖ (1 : Matrix Y Y ℂ)) * (CodeFamily.Carrier.assocMat Z Y Y *
        (((1 : Matrix Z Z ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)) *
          (CodeFamily.Carrier.rightUnitorMat Z)ᴴ))) (i, j) z = act i (z, j) := by
  have e : (act ⊗ₖ (1 : Matrix Y Y ℂ)) * (CodeFamily.Carrier.assocMat Z Y Y *
        (((1 : Matrix Z Z ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ)) *
          (CodeFamily.Carrier.rightUnitorMat Z)ᴴ)) =
      ((act ⊗ₖ (1 : Matrix Y Y ℂ)) * CodeFamily.Carrier.assocMat Z Y Y *
        ((1 : Matrix Z Z ℂ) ⊗ₖ (coordinateCopy (C := Y) * (Carrier.onesRow Y)ᴴ))) *
          (CodeFamily.Carrier.rightUnitorMat Z)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.mul_apply, Finset.sum_eq_single (z, ())]
  · simp only [conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, of_apply, ite_true, star_one, mul_one]
    rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [CodeFamily.Carrier.assocMat_mul_apply, kroneckerMap_apply, copy_mul_onesRowAdj, Matrix.one_apply]
    rw [Finset.sum_eq_single z, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      have : j ≠ b := fun h => hb h.symm
      simp [this]
    · simp
    · intro a _ ha
      rw [Finset.sum_eq_zero]
      intro b _
      by_cases hab : a = b
      · subst hab
        have : j ≠ a := fun h => ha h.symm
        simp [this]
      · simp [hab]
    · simp
    · intro z' _ hz
      rw [Finset.sum_eq_zero]
      intro a _
      rw [Finset.sum_eq_zero]
      intro b _
      simp [hz]
    · simp
  · rintro ⟨z', u⟩ _ h
    cases u
    have : z' ≠ z := fun e => h (by rw [e])
    simp [conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, this]
  · simp

/-- Multiplying by the adjoint associator matrix rebrackets the row index. -/
theorem assocMatAdj_mul_apply {X Y' Z' V : Type} [Fintype X] [DecidableEq X] [Fintype Y'] [DecidableEq Y']
    [Fintype Z'] [DecidableEq Z'] [Fintype V] (B : Matrix ((X × Y') × Z') V ℂ) (x : X) (y : Y') (z : Z') (v : V) :
    ((CodeFamily.Carrier.assocMat X Y' Z')ᴴ * B) (x, (y, z)) v = B ((x, y), z) v := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ((x, y), z)]
  · simp [CodeFamily.Carrier.assocMat, conjTranspose_apply]
  · rintro ⟨⟨x', y'⟩, z'⟩ _ h
    have : ¬ (x' = x ∧ y' = y ∧ z' = z) := fun ⟨h1, h2, h3⟩ => h (by rw [h1, h2, h3])
    simp only [CodeFamily.Carrier.assocMat, conjTranspose_apply, of_apply]
    simp [this]
  · simp

/-- Applying `1 ⊗ (onesRow · copyᴴ)` sums a matrix over the diagonal of the last two coordinates. -/
theorem oneKronCap_mul_apply {V : Type} [Fintype V] (B : Matrix (Y × (Y × Y)) V ℂ) (i : Y) (v : V) :
    (((1 : Matrix Y Y ℂ) ⊗ₖ (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)) * B) (i, ()) v =
      ∑ b, B (i, (b, b)) v := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, onesRow_copyAdj_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  · intro a _ ha
    rw [Finset.sum_eq_zero]
    intro b _
    simp [kroneckerMap_apply, Matrix.one_apply, Ne.symm ha]
  · simp

/-- **The uncurry of a map into `V ⊗ Vᵛ`** against the cap reads it back: `r (1 ⊗ cap) a^* (j ⊗ 1)` at `(i, (z, j))`
is `j_W (i, j) z`. -/
theorem uncurryMat_apply (jW : Matrix (Y × Y) W' ℂ) (i j : Y) (z : W') :
    (CodeFamily.Carrier.rightUnitorMat Y * (((1 : Matrix Y Y ℂ) ⊗ₖ (Carrier.onesRow Y * (coordinateCopy (C := Y))ᴴ)) *
        ((CodeFamily.Carrier.assocMat Y Y Y)ᴴ * (jW ⊗ₖ (1 : Matrix Y Y ℂ))))) i (z, j) = jW (i, j) z := by
  rw [rightUnitorMat_mul_apply, oneKronCap_mul_apply]
  simp only [assocMatAdj_mul_apply, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The composite of the class action with a second action on the right factor, entrywise. -/
theorem classAct_comp_apply {S : Type} [Fintype S] [DecidableEq S] (c : Y → S) (actR : Matrix Y (W' × Y) ℂ)
    (i : Y) (l : S) (y : W') (j : Y) :
    (classAct c * (((1 : Matrix S S ℂ) ⊗ₖ actR) * (CodeFamily.Carrier.assocMat S W' Y)ᴴ)) i ((l, y), j) =
      if c i = l then actR i (y, j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c i, i)]
  · rw [classAct_apply]
    simp only [and_self, ite_true, one_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single (l, (y, j))]
    · simp only [kroneckerMap_apply, Matrix.one_apply, CodeFamily.Carrier.assocMat, conjTranspose_apply, of_apply,
        and_self, ite_true, star_one, mul_one]
      split_ifs <;> simp
    · rintro ⟨a, ⟨b, d⟩⟩ _ h
      have : ¬ (l = a ∧ y = b ∧ j = d) := fun ⟨h1, h2, h3⟩ => h (by rw [h1, h2, h3])
      simp only [CodeFamily.Carrier.assocMat, conjTranspose_apply, of_apply]
      simp [this]
    · simp
  · rintro ⟨l', m⟩ _ h
    rw [classAct_apply]
    by_cases hm : m = i
    · subst hm
      have : ¬ c m = l' := fun e => h (by rw [e])
      simp [this]
    · simp [hm]
  · simp

end Matrices

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] (M : pair.ShoreMatrices C finite charts)

/-- The action matrix of `A_R` on `V` through `U`: the uncurry of `j_W` against the cap of `V`. -/
abbrev actRMat : Matrix (Fin q) (Fin q × Fin q) ℂ :=
  CodeFamily.Carrier.rightUnitorMat (Fin q) * (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
    (Carrier.onesRow (Fin q) * (coordinateCopy (C := Fin q))ᴴ)) *
    ((CodeFamily.Carrier.assocMat (Fin q) (Fin q) (Fin q))ᴴ *
      (((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))))

/-- The composite action matrix of `D_L ⊗ A_R` on `V`. -/
abbrev actCompMat : Matrix (Fin q) ((pair.rightSupport × Fin q) × Fin q) ℂ :=
  classAct (fun i => (charts.right.row i).2) *
    (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ actRMat (D := D)) *
      (CodeFamily.Carrier.assocMat pair.rightSupport (Fin q) (Fin q))ᴴ)

include M in
/-- **The class action of `D_L` on `V`** (Lemma 15.16): the pointwise product of `A_L` after `J_L`, unscaled. -/
theorem actA_hom : Carrier.Hom (M.DL.tensor M.L1) M.L1 (classAct fun i => (charts.right.row i).2) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  have h := ((M.fine_hom.kron (Carrier.Hom.id M.L1)).comp M.leftAct_hom).smul
    (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹
  have e : (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)))⁻¹ •
      ((coordinateCopy (C := Fin q))ᴴ * (fineIncidence charts.right ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      classAct fun i => (charts.right.row i).2 := by
    rw [fineIncidence_eq_smul, smul_kronecker, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (hadamardClassScale_ne_zero' _), one_smul, classAct]
  rwa [e] at h

variable (hjW : Carrier.Hom M.AR (M.L1.tensor M.Lv) ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)))

include hjW in
/-- **The action of `A_R` on `V` through `U`** (`y ↦ U diag(y) U^*`): the uncurry of `j_W` against the cap. -/
theorem actR_hom : Carrier.Hom (M.AR.tensor M.L1) M.L1 (actRMat (D := D)) :=
  (((hjW.kron (Carrier.Hom.id M.L1)).comp (Carrier.Hom.assoc M.L1 M.Lv M.L1).adjoint).comp
    ((Carrier.Hom.id M.L1).kron M.cap_hom)).comp (Carrier.hom_rightUnitor M.L1)

include hjW in
/-- **The composite action of `D_L ⊗ A_R` on `V`**: `(d ⊗ y) v ↦ P_d (Q_y v)`. -/
theorem actComp_hom : Carrier.Hom ((M.DL.tensor M.AR).tensor M.L1) M.L1 (actCompMat (D := D) (charts := charts)) :=
  ((Carrier.Hom.assoc M.DL M.AR M.L1).adjoint.comp ((Carrier.Hom.id M.DL).kron (M.actR_hom hjW))).comp M.actA_hom

include M in
/-- **`G_L(e_λ ⊗ e_y) = a^(1/2) P_λ Q_y`** (Lemma 15.16): the chart is `a^(1/2)` times the curry of the composite
action against the cup of `V`. -/
theorem outerChartL_eq_curry :
    outerChartL (core D.presentation) (fineIncidence charts.right) =
      chartUnitScale (Fin q) pair.rightSupport • ((actCompMat (D := D) (charts := charts) ⊗ₖ
        (1 : Matrix (Fin q) (Fin q) ℂ)) * (CodeFamily.Carrier.assocMat (pair.rightSupport × Fin q) (Fin q) (Fin q) *
          (((1 : Matrix (pair.rightSupport × Fin q) (pair.rightSupport × Fin q) ℂ) ⊗ₖ
            (coordinateCopy (C := Fin q) * (Carrier.onesRow (Fin q))ᴴ)) *
            (CodeFamily.Carrier.rightUnitorMat (pair.rightSupport × Fin q))ᴴ))) := by
  ext ⟨i, j⟩ ⟨l, y⟩
  rw [Matrix.smul_apply, curryActMat_apply]
  simp only [actCompMat]
  rw [classAct_comp_apply]
  simp only [actRMat]
  rw [uncurryMat_apply]
  have hjw : ((srcU D ⊗ₖ (srcU D).map star) * coordinateCopy (C := Fin q)) (i, j) y =
      srcU D i y * star (srcU D j y) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y, y)]
    · simp [coordinateCopy, kroneckerMap_apply]
    · rintro ⟨a, b⟩ _ h
      simp [coordinateCopy, h]
    · simp
  rw [hjw]
  have hq : (0 : ℝ) < q := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(Classical.arbitrary pair.rightSupport).1⟩).trans_eq
      (Fintype.card_fin q)
  have hs : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) * (q : ℂ) = 1 := by
    simp only [hadamardClassScale, Fintype.card_fin]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    rw [show ((Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ * (q : ℝ)) = 1 by
      rw [← mul_inv, Real.mul_self_sqrt hq.le, inv_mul_cancel₀ hq.ne']]
    simp
  set H := core D.presentation with hH
  show hadamardClassScale (Fin q) * (fineIncidence charts.right i l * H i y * star (H j y)) = _
  simp only [srcU, MaskedDoubleHadamardForm.normalizedSource, ← hH, Matrix.smul_apply, smul_eq_mul, star_mul',
    hadamardClassScale_adjoint, fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply,
    Equiv.refl_apply, chartUnitScale]
  by_cases h : (charts.right.row i).2 = l
  · simp only [h, ite_true]
    have hs' : hadamardClassScale (Fin q) * hadamardClassScale (Fin q) * ((Fintype.card (Fin q) : ℕ) : ℂ) = 1 := by
      rw [Fintype.card_fin]; exact hs
    linear_combination (-(hadamardClassScale (Fin q) *
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * H i y * star (H j y))) * hs'
  · simp [h]

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv)

/-- **The opened class action** `λ_A : F(D_L) ⊗ W → W`. -/
abbrev lamA :=
  (carrierTensorIso O.res M.DL M.L1 hV hp pDL pL1 (passesCarrier_tensor O.res hV hp _ _ pDL pL1)).hom ≫
    carrierHom O.res hV hp M.actA_hom (passesCarrier_tensor O.res hV hp _ _ pDL pL1) pL1

/-- **The opened action of `A_R`** `λ_R : F(A_R) ⊗ W → W`. -/
abbrev lamR :=
  (carrierTensorIso O.res M.AR M.L1 hV hp pAR pL1 (passesCarrier_tensor O.res hV hp _ _ pAR pL1)).hom ≫
    carrierHom O.res hV hp (M.actR_hom hjW) (passesCarrier_tensor O.res hV hp _ _ pAR pL1) pL1

/-- The opened composite action of `D_L ⊗ A_R` on `W`. -/
abbrev lamC :=
  (carrierTensorIso O.res (M.DL.tensor M.AR) M.L1 hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pL1
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pL1)).hom ≫
    carrierHom O.res hV hp (M.actComp_hom hjW)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDL pAR) pL1) pL1

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
