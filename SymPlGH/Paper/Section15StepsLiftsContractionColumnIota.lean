module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnHost

/-!
# Section 15.11, Lemma 15.42 (8a) on the other side: the embedding `ι` of the transfer wire read through the host

The embedding `ι : 𝒥' → 𝒱' = p𝒩 ⊗ Ȳ' ⊗ Z' ⊗ Y'` of Lemma 15.36 is the gluing map `Θ_{V,Vᵛ}` of the host with the
corner vectors `u_s = Θ_V(p ⊗ e_s)` and `v_{s'} = Θ_{Vᵛ}(p ⊗ e_{s'})` inserted on both sides, read through the
chart `H = L_p ⊗ G'` of the host: `(ι x)(s, w, s') = (H^* Θ(u_s ⊗ x ⊗ v_{s'}))(w)`. Both sides contract the two letters
of `x` with the corner columns `Ū'_m(·, s)`, `U'_m(·, s')` and project onto the host.

* `cornerU`, `cornerV`, `cornerU_apply`, `cornerV_apply`: the corner vectors;
* `lastProd_cornerU_apply`, `firstProd_cornerV_apply`: the multiplications of their letters;
* `cornerKl`, `cornerK`: the contraction with the corner columns, cut to `𝒥'`;
* `hostGlue_corner`: **`H^* Θ(u_s ⊗ x ⊗ v_{s'}) = K_{s s'} x`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps.Corner

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts) (k : ℕ) (r : Fin k)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "T'" => pair.leftSupport
local notation "εA" => concatGen (listL k) M.AR (Y := Fin q)
local notation "pR" => placeOne (outerCodeFamily _ _ M.hL M.hR) (listL k) r charts.left.referenceClass
local notation "tv" => Evaluation.Frames.tensorVec

/-- The corner vector `u_s = Θ_V(p ⊗ e_s)` of `V_(R,-1)^p`. -/
abbrev cornerU (s : T') : ListTupC M k × strType q [true] → ℂ := legThetaColumn M k r true *ᵥ tv pR (Pi.single s 1)

/-- The corner vector `v_{s'} = Θ_{Vᵛ}(p ⊗ e_{s'})` of `V_(R,1)^p`. -/
abbrev cornerV (s' : T') : ListTupC M k × strType q [false] → ℂ := legThetaColumn M k r false *ᵥ tv pR (Pi.single s' 1)

theorem legThetaTrue_eq (w : ListTupC M k → ℂ) (s : T') :
    legThetaColumn M k r true *ᵥ tv w (Pi.single s 1) =
      tv (listLeft (OF) (listL k) pR *ᵥ w) (fun y : strType q [true] => cornerUR charts y.1 s) := by
  rw [legThetaColumn]
  erw [kron_mulVec_tv]
  refine congrArg₂ Evaluation.Frames.tensorVec (by rfl) ?_
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legUColumn (charts := charts) true z s) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legUColumn]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem legThetaTrue_apply (w : ListTupC M k → ℂ) (s : T') (g : ListTupC M k) (y : strType q [true]) :
    (legThetaColumn M k r true *ᵥ tv w (Pi.single s 1)) (g, y) =
      (listLeft (OF) (listL k) pR *ᵥ w) g * cornerUR charts y.1 s := by
  rw [legThetaTrue_eq]
  rfl

theorem legThetaFalse_eq (w : ListTupC M k → ℂ) (s : T') :
    legThetaColumn M k r false *ᵥ tv w (Pi.single s 1) =
      tv (listLeft (OF) (listL k) pR *ᵥ w) (fun y : strType q [false] => star (cornerUR charts y.1 s)) := by
  rw [legThetaColumn]
  erw [kron_mulVec_tv]
  refine congrArg₂ Evaluation.Frames.tensorVec (by rfl) ?_
  funext ⟨y, u⟩
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  change (∑ z : Fin q, strRightUnit (Fin q) (y, u) z * legUColumn (charts := charts) false z s) = _
  rw [Finset.sum_eq_single y]
  · simp [strRightUnit, legUColumn]
  · intro b _ hb; simp [strRightUnit, Ne.symm hb]
  · simp

theorem legThetaFalse_apply (w : ListTupC M k → ℂ) (s : T') (g : ListTupC M k) (y : strType q [false]) :
    (legThetaColumn M k r false *ᵥ tv w (Pi.single s 1)) (g, y) =
      (listLeft (OF) (listL k) pR *ᵥ w) g * star (cornerUR charts y.1 s) := by
  rw [legThetaFalse_eq]
  rfl

theorem cornerV_apply (s' : T') (g : ListTupC M k) (y : strType q [false]) :
    cornerV M k r s' (g, y) = pR g * star (cornerUR charts y.1 s') := by
  rw [cornerV, legThetaFalse_apply, listLeft_pR_mulVecColumn M k r]

theorem listRight_pR (η : ListTupC M k → ℂ) :
    listLeft (OF) (listL k) pR *ᵥ (listRight (OF) (listL k) η *ᵥ pR) = listLeft (OF) (listL k) pR *ᵥ η := by
  rw [Matrix.mulVec_mulVec, listLeft_listRight_comm, ← Matrix.mulVec_mulVec, listLeft_pR_mulVecColumn M k r]
  funext g
  simp only [Matrix.mulVec, dotProduct, listRight, listLeft, rightMulM, leftMulM, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **The multiplication of the corner vector by `z`**: `(u_s · z)(g, y) = (l(p) z)(g, y) Ū'_m(y, s)`. -/
theorem lastProd_cornerU_apply (s : T') (z : ListTupC M k × Fin q → ℂ) (g : ListTupC M k) (y : strType q [true]) :
    lastProdColumn M k [] true (cornerU M k r s) z (g, y) =
      (adjLeft (OF) (listL k) pR *ᵥ z) (g, y.1) * cornerUR charts y.1 s := by
  rw [lastProd_applyColumn]
  have h : adjRight (OF) (listL k) ((KK).strCarrier [true]) (fun h => z (h, strLast [] true y)) *
      legThetaColumn M k r true = legThetaColumn M k r true *
        (listRight (OF) (listL k) (fun h => z (h, strLast [] true y)) ⊗ₖ (1 : Matrix T' T' ℂ)) :=
    legTheta_adjRightColumn' M k r true (fun h => z (h, strLast [] true y))
  have e : adjRight (OF) (listL k) ((KK).strCarrier [true]) (fun h => z (h, strLast [] true y)) *ᵥ cornerU M k r s =
      legThetaColumn M k r true *ᵥ tv (listRight (OF) (listL k) (fun h => z (h, strLast [] true y)) *ᵥ pR)
        (Pi.single s 1) := by
    rw [cornerU, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  change (adjRight (OF) (listL k) ((KK).strCarrier [true]) (fun h => z (h, strLast [] true y)) *ᵥ cornerU M k r s)
    (g, y) = _
  rw [e, legThetaTrue_apply, listRight_pR M k r, kron_one_mulVec_apply']
  rfl

/-- **The multiplication of the corner vector by `z`**: `(z · v_{s'})(g, y) = (r(p) z)(g, y) U'_m(y, s')`. -/
theorem firstProd_cornerV_apply (s' : T') (z : ListTupC M k × Fin q → ℂ) (g : ListTupC M k) (y : strType q [false]) :
    firstProdColumn M k false [] z (cornerV M k r s') (g, y) =
      star (cornerUR charts y.1 s') * (adjRight (OF) (listL k) M.AR pR *ᵥ z) (g, y.1) := by
  rw [firstProd_applyColumn]
  have e : (fun h => cornerV M k r s' (h, y)) = star (cornerUR charts y.1 s') • pR := by
    funext h
    rw [cornerV_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

theorem returning_cornerU (s : T') :
    returning (KK) (listL k) pR [true] *ᵥ cornerU M k r s = cornerU M k r s := by
  rw [cornerU, Matrix.mulVec_mulVec, (legTheta_dataColumn M k r true).Q_mul]

theorem returning_cornerV (s' : T') :
    returning (KK) (listL k) pR [false] *ᵥ cornerV M k r s' = cornerV M k r s' := by
  rw [cornerV, Matrix.mulVec_mulVec, (legTheta_dataColumn M k r false).Q_mul]

theorem hostChart_adj_returning :
    (hostStrChartC M k r)ᴴ * returning (KK) (listL k) pR [true, false] = (hostStrChartC M k r)ᴴ := by
  rw [← hostStrChart_coiso M k r, ← Matrix.mul_assoc, hostStrChart_iso M k r,
    show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
    conjTranspose_kronecker, ← mul_kronecker_mul, listLeft_pR_hermColumn M k r, listLeft_pR_idemColumn M k r,
    Matrix.one_mul]

theorem strConcatTF_apply (A : ListTupC M k × strType q [true] → ℂ) (B : ListTupC M k × strType q [false] → ℂ)
    (g : ListTupC M k) (j : Fin q × Fin q) :
    (strConcat (KK) (listL k) [true] [false] *ᵥ tv A B) (g, (hostStrEquiv (q := q)).symm j) =
      (adjRight (OF) (listL k) ((KK).strCarrier [true]) (fun h => B (h, strOne false j.2)) *ᵥ A)
        (g, strOne true j.1) :=
  strConcat_mulVec_tensorVec_applyColumn M k [true] [false] A B g ((hostStrEquiv (q := q)).symm j)

/-- **The contraction with the corner columns**, `K_{s s'}(w, j) = conj G'(j, w) Ū'_m(j₁, s) U'_m(j₂, s')`. -/
def cornerKl (s s' : T') : Matrix (T' × Fin q) (Fin q × Fin q) ℂ :=
  Matrix.of fun w j => star (hostZChartR charts j w) * cornerUR charts j.1 s * star (cornerUR charts j.2 s')

/-- `K_{s s'}` on the transfer wire, cut to `𝒥'`. -/
def cornerK (s s' : T') : Matrix (ListTupC M k × (T' × Fin q)) (ListTupC M k × (Fin q × Fin q)) ℂ :=
  (listLeft (OF) (listL k) pR ⊗ₖ cornerKl (charts := charts) s s') * transferProjC M k r

/-- The insertion `x ↦ u_s ⊗ x ⊗ v_{s'}`. -/
def insCorner (s s' : T') : Matrix (((ListTupC M k × strType q [true]) × (ListTupC M k × (Fin q × Fin q))) ×
    (ListTupC M k × strType q [false])) (ListTupC M k × (Fin q × Fin q)) ℂ :=
  Matrix.of fun a x => cornerU M k r s a.1.1 * (if a.1.2 = x then 1 else 0) * cornerV M k r s' a.2

theorem insCorner_mulVec (s s' : T') (x : ListTupC M k × (Fin q × Fin q) → ℂ) :
    insCorner M k r s s' *ᵥ x = tv (tv (cornerU M k r s) x) (cornerV M k r s') := by
  funext ⟨⟨a, b⟩, c⟩
  simp only [Matrix.mulVec, dotProduct, insCorner, Matrix.of_apply, Evaluation.Frames.tensorVec, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem kronMulVec_apply' {A B C E : Type} [Fintype B] [Fintype E] (X : Matrix A B ℂ) (Y : Matrix C E ℂ)
    (W : B × E → ℂ) (a : A) (c : C) : ((X ⊗ₖ Y) *ᵥ W) (a, c) = ∑ b, ∑ e, X a b * Y c e * W (b, e) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]

/-- **`H^* Θ(u_s ⊗ x ⊗ v_{s'}) = K_{s s'} x`**, on `x = ε(z₁ ⊗ z₂)`. -/
theorem hostGlue_corner_tv (s s' : T') (z₁ z₂ : ListTupC M k × Fin q → ℂ) :
    (hostStrChartC M k r)ᴴ *ᵥ (gluingFront M k r false [] *ᵥ
        tv (tv (cornerU M k r s) (εA *ᵥ tv z₁ z₂)) (cornerV M k r s')) =
      cornerK M k r s s' *ᵥ (εA *ᵥ tv z₁ z₂) := by
  rw [gluingFront_normal, returning_cornerU, returning_cornerV, Matrix.mulVec_mulVec, hostChart_adj_returning,
    cornerK, ← Matrix.mulVec_mulVec, transferProj_concat_mulVecColumn]
  set y := εA *ᵥ tv (adjLeft (OF) (listL k) pR *ᵥ z₁) (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) with hy
  have hW : ∀ (g : ListTupC M k) (j : Fin q × Fin q),
      (strConcat (KK) (listL k) [true] [false] *ᵥ tv
        (lastProdColumn M k [] true (cornerU M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁))
        (firstProdColumn M k false [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (cornerV M k r s')))
        (g, (hostStrEquiv (q := q)).symm j) =
      cornerUR charts j.1 s * star (cornerUR charts j.2 s') * y (g, j) := by
    intro g j
    rw [strConcatTF_apply]
    have hB : (fun h => firstProdColumn M k false [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (cornerV M k r s')
        (h, strOne false j.2)) = star (cornerUR charts j.2 s') •
          (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, j.2)) := by
      funext h
      rw [firstProd_cornerV_apply, adjRight_adjRight_mulVecColumn]
      rfl
    rw [hB, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hL := lastProd_adjRight M k [] true (cornerU M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁)
      (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, j.2))
    rw [show adjRight (OF) (listL k) ((KK).strCarrier [true]) (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, j.2)) *ᵥ
        lastProdColumn M k [] true (cornerU M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁) =
      lastProdColumn M k [] true (cornerU M k r s) (adjRight (OF) (listL k) M.AR
        (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, j.2)) *ᵥ (adjLeft (OF) (listL k) pR *ᵥ z₁)) from hL.symm,
      lastProd_cornerU_apply]
    rw [Matrix.mulVec_mulVec, adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, adjLeft_adjLeft_mulVecColumn]
    rw [hy, concatGen_mulVec_tensorVec]
    simp only [strOne_fst]
    ring
  funext ⟨g, w⟩
  rw [show hostStrChartC M k r = listLeft (OF) (listL k) pR ⊗ₖ hostChartG (charts := charts) from rfl,
    conjTranspose_kronecker, listLeft_pR_hermColumn M k r, kronMulVec_apply', kronMulVec_apply']
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← (hostStrEquiv (q := q)).symm.sum_comp]
  simp only [hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id, cornerKl,
    Matrix.of_apply]
  ring

/-- **`H^* Θ(u_s ⊗ · ⊗ v_{s'}) = K_{s s'}`** as matrices. -/
theorem hostGlue_corner (s s' : T') :
    (hostStrChartC M k r)ᴴ * gluingFront M k r false [] * insCorner M k r s s' = cornerK M k r s s' := by
  refine eq_of_mul_coiso (concatGen_coisometry (listL k) M.AR (Y := Fin q)) (Matrix.ext_of_mulVec_single fun i => ?_)
  obtain ⟨a, b⟩ := i
  rw [single_pair_tensorVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, insCorner_mulVec, hostGlue_corner_tv]

theorem one_kron_mulVec_apply' {A B C : Type} [Fintype A] [DecidableEq A] [Fintype C] (Y : Matrix B C ℂ)
    (W : A × C → ℂ) (a : A) (b : B) : (((1 : Matrix A A ℂ) ⊗ₖ Y) *ᵥ W) (a, b) = ∑ c, Y b c * W (a, c) := by
  rw [kronMulVec_apply', Finset.sum_eq_single a]
  · simp
  · intro a' _ ha; simp [Matrix.one_apply, Ne.symm ha]
  · simp

/-- **The entries of `ι`** are the contractions with the corner columns: `(ι x)(g, s, w, s') = (K_{s s'} x)(g, w)`. -/
theorem iotaV_cornerK (x : ListTupC M k × (Fin q × Fin q) → ℂ) (g : ListTupC M k) (s s' : T') (w : T' × Fin q) :
    (transferIotaVC M k r *ᵥ x) (g, (s, (w, s'))) = (cornerK M k r s s' *ᵥ x) (g, w) := by
  rw [← iotaV_projC M k r, ← Matrix.mulVec_mulVec, iotaV_factorC, cornerK, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set y := transferProjC M k r *ᵥ x with hy
  rw [one_kron_mulVec_apply', kronMulVec_apply']
  simp only [kron_one_mulVec_apply', one_kron_mulVec_apply', Matrix.conjTranspose_apply, xiInnerC,
    Matrix.of_apply, deltaTwo_applyC]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (j.1, (j.1, (j.2, j.2)))]
  · simp only [if_true, cornerKl, Matrix.of_apply, star_mul', star_star]
    ring
  · intro a _ ha; simp [ha]
  · simp

end SymPlGH.Paper.Section15Steps.Corner
