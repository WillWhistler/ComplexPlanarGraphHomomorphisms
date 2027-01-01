module

public import SymPlGH.Paper.Section15StepsTransferActions
public import SymPlGH.Paper.Section15StepsColumnsTransferIota

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.36 (7e) on the other side: the actions of the fine classes of columns on the transfer wire

A function that is constant on the fine classes of columns commutes with the entries of the passage of the coarse
classes of rows through a leg of the mirror shore: the indicator of a fine class of columns is transparent for the
passage through `A' = R_0`, and the legs `V_(R,-1)`, `V_(R,1)` and `A'` carry their pointwise products naturally.

* `legColAction_comm_AR`, `legColAction_comm_R1`, `legColAction_comm_Rv`: the multiplication by the indicator of a
  fine class of columns commutes with the entries of the passages of `C_L` through `A'`, `V_(R,-1)`, `V_(R,1)`;
* `iotaV_firstC`, `iotaV_lastC`: `ι` carries the actions on the two letters of `𝒥'` to the actions `ȷ̄'` on `Ȳ'`
  and `ȷ'` on `Y'`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

/-- **The action of a fine class of columns on a mirror leg**: the multiplication by the indicator of the class. -/
def legColAction (ψ : pair.leftSupport) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.diagonal fun x => if (charts.left.row x).2 = ψ then 1 else 0

include M in
/-- **The blocks of a passage through `V_(R,1)` are the transposes of the blocks through `V_(R,-1)`.** -/
theorem Rv_mateC (s : Bool) (a c : (outerCodeFamily _ _ M.hL M.hR).X s) :
    passageBlock (M.Rv.pass s) a c = (passageBlock (M.R1.pass s) c a)ᵀ := by
  rw [mirror_legMate M s, SymPlGH.Paper.StepsDualYB.passageBlock_mate]
  ext i j
  have hh := congrFun (congrFun ((M.R1.magic s).hermitian c a).eq i) j
  rw [Matrix.conjTranspose_apply] at hh
  simp only [Matrix.map_apply, Matrix.transpose_apply]
  rw [← hh, star_star]

/-- The indicator of a fine class of columns, a function on the columns. -/
abbrev colIndicator (φ : pair.leftSupport) : Fin q → ℂ := fun x => if (charts.left.row x).2 = φ then 1 else 0

theorem legColAction_eq (φ : pair.leftSupport) :
    legColAction (charts := charts) φ = Matrix.diagonal (colIndicator (charts := charts) φ) := rfl

include M in
/-- **The indicator of a fine class of columns is transparent** for the passage of `C_L` through `A`. -/
theorem colIndicator_transparent (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (φ : pair.leftSupport) :
    passageBlock (M.AR.pass false) a b *ᵥ colIndicator (charts := charts) φ =
      if a = b then colIndicator (charts := charts) φ else 0 := by
  have h := M.fineR_hom false a b
  have hb : passageBlock (M.DR.pass false) a b = if a = b then 1 else 0 := by
    rw [M.DR_false]; exact coordinateCodeExchange_block a b
  rw [hb] at h
  have hs : hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  have hf : colIndicator (charts := charts) φ =
      (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹ •
        (fun x => fineIncidence charts.left x φ) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, fineIncidence_apply]
    split_ifs
    · rw [inv_mul_cancel₀ hs]
    · simp
  have hcol : passageBlock (M.AR.pass false) a b *ᵥ (fun x => fineIncidence charts.left x φ) =
      if a = b then (fun x => fineIncidence charts.left x φ) else 0 := by
    funext x
    have e := congrFun (congrFun h x) φ
    simp only [Matrix.mul_apply] at e
    simp only [Matrix.mulVec, dotProduct]
    rw [e]
    split_ifs <;> simp [Matrix.mul_apply, Matrix.one_apply]
  rw [hf, Matrix.mulVec_smul, hcol]
  split_ifs <;> simp

include M in
theorem legColAction_comm_AR (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (φ : pair.leftSupport) :
    passageBlock (M.AR.pass false) a b * legColAction (charts := charts) φ =
      legColAction (charts := charts) φ * passageBlock (M.AR.pass false) a b := by
  rw [legColAction_eq]
  refine mul_diagonal_comm _ _ fun x y => ?_
  set f := colIndicator (charts := charts) φ
  have ht : ∀ v, ∑ c, passageBlock (M.AR.pass false) a v x c * f c = if a = v then f x else 0 := by
    intro v
    have := congrFun (colIndicator_transparent M a v φ) x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this]; split_ifs <;> rfl
  calc passageBlock (M.AR.pass false) a b x y * f y
      = ∑ c, (if y = c then passageBlock (M.AR.pass false) a b x y else 0) * f c := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ c, (∑ v, passageBlock (M.AR.pass false) v b x y * passageBlock (M.AR.pass false) a v x c) * f c :=
        Finset.sum_congr rfl fun c _ => by rw [M.AR_magic false b a x y c]
    _ = ∑ v, passageBlock (M.AR.pass false) v b x y * ∑ c, passageBlock (M.AR.pass false) a v x c * f c := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ v, passageBlock (M.AR.pass false) v b x y * (if a = v then f x else 0) :=
        Finset.sum_congr rfl fun v _ => by rw [ht v]
    _ = f x * passageBlock (M.AR.pass false) a b x y := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

include M in
theorem legColAction_comm_R1 (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (φ : pair.leftSupport) :
    passageBlock (M.R1.pass false) a b * legColAction (charts := charts) φ =
      legColAction (charts := charts) φ * passageBlock (M.R1.pass false) a b := by
  rw [legColAction_eq]
  refine mul_diagonal_comm _ _ fun x y => ?_
  set f := colIndicator (charts := charts) φ
  have ht : ∀ v, ∑ c, passageBlock (M.AR.pass false) a v x c * f c = if a = v then f x else 0 := by
    intro v
    have := congrFun (colIndicator_transparent M a v φ) x
    simp only [Matrix.mulVec, dotProduct] at this
    rw [this]; split_ifs <;> rfl
  have hom : ∀ z, (if y = z then passageBlock (M.R1.pass false) a b x y else 0) =
      ∑ h, passageBlock (M.R1.pass false) h b x y * passageBlock (M.AR.pass false) a h x z := by
    intro z
    have e := congrArg (fun A : Matrix (Fin q) (Fin q × Fin q) ℂ => A x (y, z)) (M.rightActR_hom false a b)
    simp only [Carrier.tensor_pass, passageBlock_successiveCarrierPassage, Matrix.mul_apply, Matrix.sum_apply,
      kroneckerMap_apply, Matrix.conjTranspose_apply, coordinateCopy, Fintype.sum_prod_type, Prod.mk.injEq,
      apply_ite star, star_one, star_zero, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, ite_and,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e
    rw [← e]
    by_cases hyz : y = z
    · subst hyz; simp
    · simp [hyz, Ne.symm hyz]
  calc passageBlock (M.R1.pass false) a b x y * f y
      = ∑ c, (if y = c then passageBlock (M.R1.pass false) a b x y else 0) * f c := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ c, (∑ v, passageBlock (M.R1.pass false) v b x y * passageBlock (M.AR.pass false) a v x c) * f c :=
        Finset.sum_congr rfl fun c _ => by rw [hom c]
    _ = ∑ v, passageBlock (M.R1.pass false) v b x y * ∑ c, passageBlock (M.AR.pass false) a v x c * f c := by
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ v, passageBlock (M.R1.pass false) v b x y * (if a = v then f x else 0) :=
        Finset.sum_congr rfl fun v _ => by rw [ht v]
    _ = f x * passageBlock (M.R1.pass false) a b x y := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring

include M in
theorem legColAction_comm_Rv (a b : (outerCodeFamily _ _ M.hL M.hR).X false) (φ : pair.leftSupport) :
    passageBlock (M.Rv.pass false) a b * legColAction (charts := charts) φ =
      legColAction (charts := charts) φ * passageBlock (M.Rv.pass false) a b := by
  have hd : (legColAction (charts := charts) φ)ᵀ = legColAction (charts := charts) φ := by
    rw [legColAction_eq, Matrix.diagonal_transpose]
  haveI := M.nonemptyT
  rw [Rv_mateC M false a b]
  have e := congrArg Matrix.transpose (legColAction_comm_R1 M b a φ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hd] at e
  exact e.symm

/-! ### `ι` carries the actions on the transfer wire to the actions on `𝒱` -/

include M in
/-- The T-form identity: `U'^* P_ψ = J_ψ U'^*` for the masked source `U'` of the left chart. -/
theorem source_classDiagonalT (φ : pair.leftSupport) :
    charts.left.maskedSourceᴴ * legColAction (charts := charts) φ =
      charts.left.fineSourceCorner φ * charts.left.maskedSourceᴴ := by
  have hc := charts.left.classDiagonal_mul_source charts.leftForm M.hadamard.transpose φ
  have hU := charts.left.maskedSource_isometry M.hadamard.transpose
  have e : legColAction (charts := charts) φ = charts.left.classDiagonal φ := rfl
  rw [e]
  symm
  calc charts.left.fineSourceCorner φ * charts.left.maskedSourceᴴ
      = charts.left.maskedSourceᴴ * (charts.left.classDiagonal φ *
          (charts.left.maskedSource * charts.left.maskedSourceᴴ)) := by
        rw [MaskedHadamardClassNumbering.fineSourceCorner]
        simp only [Matrix.mul_assoc]
        rfl
    _ = charts.left.maskedSourceᴴ * ((charts.left.maskedSource * charts.left.maskedSourceᴴ) *
          charts.left.classDiagonal φ) := by rw [hc]
    _ = charts.left.maskedSourceᴴ * charts.left.classDiagonal φ := by
        simp only [← Matrix.mul_assoc]; rw [hU, Matrix.one_mul]

include M in
theorem source_classDiagonalC (φ : pair.leftSupport) :
    (cornerUR charts)ᴴ * legColAction (charts := charts) φ =
      cornerJR charts φ * (cornerUR charts)ᴴ := by
  have h := source_classDiagonalT M φ
  ext i j
  have e := congrArg (fun A : Matrix pair.leftSupport (Fin q) ℂ => star (A i j)) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.map_apply,
    cornerJR, cornerUR] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [legColAction, Matrix.diagonal_apply]
  split_ifs <;> simp

include M in
theorem sourceBar_classDiagonalC (φ : pair.leftSupport) :
    ((cornerUR charts).map star)ᴴ * legColAction (charts := charts) φ =
      cornerJDualR (charts := charts) φ * ((cornerUR charts).map star)ᴴ := by
  have h := source_classDiagonalC M φ
  ext i j
  have e := congrArg (fun A : Matrix pair.leftSupport (Fin q) ℂ => star (A i j)) h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star, Matrix.map_apply,
    cornerJDualR] at e ⊢
  rw [← e]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [legColAction_eq, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem deltaTwo_firstC (B : Matrix (Fin q) (Fin q) ℂ) (hB : ∀ x y, x ≠ y → B x y = 0) :
    (deltaTwoC (q := q)) * (B ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      (B ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)) * deltaTwoC (q := q) := by
  ext ⟨a1, a2, a3, a4⟩ ⟨j1, j2⟩
  erw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, deltaTwo_applyC, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h12 : a1 = a2
  · subst h12; by_cases h : a1 = j1
    · subst h; simp
    · simp [h, hB _ _ h, hB _ _ (Ne.symm h)]
  · by_cases h1 : a2 = j1
    · subst h1; simp [h12, hB _ _ h12]
    · first | simp [h12, h1, Ne.symm h12] | simp_all | skip

theorem deltaTwo_lastC (B : Matrix (Fin q) (Fin q) ℂ) (hB : ∀ x y, x ≠ y → B x y = 0) :
    (deltaTwoC (q := q)) * ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B) =
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ B))) * deltaTwoC (q := q) := by
  ext ⟨a1, a2, a3, a4⟩ ⟨j1, j2⟩
  erw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, deltaTwo_applyC, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Prod.mk.injEq, ite_and, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : a1 = j1 <;> by_cases h2 : a2 = j1 <;> by_cases h3 : a3 = j2 <;> by_cases h4 : a4 = j2 <;>
    simp_all [eq_comm]

theorem legColAction_offDiag (φ : pair.leftSupport) (x y : Fin q) (h : x ≠ y) :
    legColAction (charts := charts) φ x y = 0 := by
  rw [legColAction_eq, Matrix.diagonal_apply_ne _ h]

/-- **`ι` carries the action on the first letter of `𝒥` to the action on the letter `Ȳ` of `𝒱`.** -/
theorem iotaV_firstC (φ : pair.leftSupport) (k : ℕ) (r : Fin k) :
    transferIotaVC M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        (legColAction (charts := charts) φ ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ (cornerJDualR (charts := charts) φ ⊗ₖ
        (1 : Matrix ((pair.leftSupport × Fin q) × pair.leftSupport) _ ℂ))) * transferIotaVC M k r := by
  set P := legColAction (charts := charts) φ
  have hD' : gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun x => if x = refCC M then deltaTwoC (q := q) else 0) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun _ => P ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun _ => P ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ)) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun x => if x = refCC M then deltaTwoC (q := q) else 0) := by
    erw [gradMat_mul, gradMat_mul]
    congr 1
    funext x
    split_ifs
    · exact deltaTwo_firstC P (legColAction_offDiag φ)
    · simp
  rw [gradMat_iteC, gradMat_const, gradMat_const] at hD'
  have hX : (ambEmbedC M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        (P ⊗ₖ (1 : Matrix (Fin q × (Fin q × Fin q)) _ ℂ))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ (cornerJDualR (charts := charts) φ ⊗ₖ
        (1 : Matrix ((pair.leftSupport × Fin q) × pair.leftSupport) _ ℂ))) * (ambEmbedC M k)ᴴ := by
    have hb := sourceBar_classDiagonalC M φ
    ext v a
    have e := congrArg (fun A : Matrix pair.leftSupport (Fin q) ℂ => A v.2.1 a.2.1) hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_star] at e
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ambEmbedC, Matrix.of_apply, kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero, star_star,
      ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h1 : a.1 = v.1
    · rw [if_pos h1, if_pos h1.symm]
      have e2 : ∑ x, (cornerUR charts) x v.2.1 * P x a.2.1 =
          ∑ x, cornerJDualR (charts := charts) φ v.2.1 x * (cornerUR charts) a.2.1 x := by
        simpa only [cornerJDualR, cornerJR, cornerUR, Matrix.map_apply, star_star] using e
      calc ∑ x, (cornerUR charts) x v.2.1 * star (hostZChartR charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
            star ((cornerUR charts) a.2.2.2.2 v.2.2.2) * P x a.2.1
          = (∑ x, (cornerUR charts) x v.2.1 * P x a.2.1) *
              (star (hostZChartR charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
                star ((cornerUR charts) a.2.2.2.2 v.2.2.2)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [e2, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    · rw [if_neg h1, if_neg (Ne.symm h1)]
  rw [iotaV_eqC, Matrix.mul_assoc, hD']
  refine ((Matrix.mul_assoc _ _ _).symm).trans ?_
  rw [hX]
  exact Matrix.mul_assoc _ _ _

/-- **`ι` carries the action on the second letter of `𝒥` to the action on the letter `Y` of `𝒱`.** -/
theorem iotaV_lastC (φ : pair.leftSupport) (k : ℕ) (r : Fin k) :
    transferIotaVC M k r * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ legColAction (charts := charts) φ)) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ ((1 : Matrix pair.leftSupport _ ℂ) ⊗ₖ
        ((1 : Matrix (pair.leftSupport × Fin q) _ ℂ) ⊗ₖ cornerJR charts φ))) * transferIotaVC M k r := by
  set P := legColAction (charts := charts) φ
  have hD' : gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun x => if x = refCC M then deltaTwoC (q := q) else 0) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P) =
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun _ => (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
          ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P))) *
      gradMat (outerCodeFamily _ _ M.hL M.hR) (listL k) r
        (fun x => if x = refCC M then deltaTwoC (q := q) else 0) := by
    erw [gradMat_mul, gradMat_mul]
    congr 1
    funext x
    split_ifs
    · exact deltaTwo_lastC P (legColAction_offDiag φ)
    · simp
  rw [gradMat_iteC, gradMat_const, gradMat_const] at hD'
  have hX : (ambEmbedC M k)ᴴ * ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ
        ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
          ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ P)))) =
      ((1 : Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k)) _ ℂ) ⊗ₖ ((1 : Matrix pair.leftSupport _ ℂ) ⊗ₖ
        ((1 : Matrix (pair.leftSupport × Fin q) _ ℂ) ⊗ₖ cornerJR charts φ))) * (ambEmbedC M k)ᴴ := by
    have hb := source_classDiagonalC M φ
    ext v a
    have e := congrArg (fun A : Matrix pair.leftSupport (Fin q) ℂ => A v.2.2.2 a.2.2.2.2) hb
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at e
    erw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, ambEmbedC, Matrix.of_apply, kroneckerMap_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Fintype.sum_prod_type, star_mul', apply_ite star, star_one, star_zero, star_star,
      ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.mk.injEq, ite_and]
    by_cases h1 : a.1 = v.1
    · rw [if_pos h1, if_pos h1.symm]
      have e2 : ∑ x, star ((cornerUR charts) x v.2.2.2) * P x a.2.2.2.2 =
          ∑ x, cornerJR charts φ v.2.2.2 x * star ((cornerUR charts) a.2.2.2.2 x) := e
      calc ∑ x, (cornerUR charts) a.2.1 v.2.1 * star (hostZChartR charts (a.2.2.1, a.2.2.2.1) v.2.2.1) *
            star ((cornerUR charts) x v.2.2.2) * P x a.2.2.2.2
          = (∑ x, star ((cornerUR charts) x v.2.2.2) * P x a.2.2.2.2) *
              ((cornerUR charts) a.2.1 v.2.1 * star (hostZChartR charts (a.2.2.1, a.2.2.2.1) v.2.2.1)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = _ := by
            rw [e2, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    · rw [if_neg h1, if_neg (Ne.symm h1)]
  rw [iotaV_eqC, Matrix.mul_assoc, hD']
  refine ((Matrix.mul_assoc _ _ _).symm).trans ?_
  rw [hX]
  exact Matrix.mul_assoc _ _ _

/-! ### The statements of the actions on the transfer wire -/

variable (k : ℕ) (r : Fin k)

/-- **The action of the fine classes of columns on the first letter of the transfer wire**, `D ⊗ 𝒥 → 𝒥`: the
multiplication of the first letter `A` by the indicator of the class. -/
def transferFirstActionC :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))
      (pair.leftSupport × ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))) ℂ :=
  Matrix.of fun z w => (if z.1 = w.2.1 then 1 else 0) * legColAction (charts := charts) w.1 z.2.1 w.2.2.1 *
    (if z.2.2 = w.2.2.2 then 1 else 0)

/-- **The action of the fine classes of columns on the second letter of the transfer wire**, `𝒥 ⊗ D → 𝒥`. -/
def transferLastActionC :
    Matrix ((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q))
      (((outerCodeFamily _ _ M.hL M.hR).Tup (listL k) × (Fin q × Fin q)) × pair.leftSupport) ℂ :=
  Matrix.of fun z w => (if z.1 = w.1.1 then 1 else 0) * (if z.2.1 = w.1.2.1 then 1 else 0) *
    legColAction (charts := charts) w.2 z.2.2 w.1.2.2

/-- **Lemma 15.36, the passage `c_𝒥` commutes with the two actions of the list algebra** on `𝒩 ⊗ A ⊗ A`, the right
action through the carrier `A ⊗ A`. -/
def transferPass_actions_statementC : Prop :=
  ∀ (η : (outerCodeFamily _ _ M.hL M.hR).Tup (listL k) → ℂ) (a b : pair.leftSupport),
    passageBlock (transferPassC M k r) a b * adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η =
        adjLeft (outerCodeFamily _ _ M.hL M.hR) (listL k) η * passageBlock (transferPassC M k r) a b ∧
      passageBlock (transferPassC M k r) a b * adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η =
        adjRight (outerCodeFamily _ _ M.hL M.hR) (listL k) (M.AR.tensor M.AR) η * passageBlock (transferPassC M k r) a b

/-- **Lemma 15.36, the actions of the fine classes of columns on the two letters of the transfer wire commute with
the passages** (the passage of `D` through `D` being the self-passage `σ`), in the form of 7g (ii). -/
def transferPass_letters_statementC : Prop :=
  transferPassC M k r * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferFirstActionC M k) =
      (transferFirstActionC M k ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        successiveCarrierPassage (fineSelfR M) (transferPassC M k r) ∧
    transferPassC M k r * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ transferLastActionC M k) =
      (transferLastActionC M k ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        successiveCarrierPassage (transferPassC M k r) (fineSelfR M)

end Corner

end SymPlGH.Paper.Section15Steps
