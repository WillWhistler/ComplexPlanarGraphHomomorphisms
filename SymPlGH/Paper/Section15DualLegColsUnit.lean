module

public import SymPlGH.Paper.Section15StepsLiftsContractionColumnIota
public import SymPlGH.Paper.Section15StepsLiftsContractionColumnMiddle
public import SymPlGH.Paper.Section15StepsCapsUncutColsHostMid
public import SymPlGH.Paper.Section15StepsCapsUncutColsFalseAssembly
public import SymPlGH.Paper.Section15StepsCapsUncutRowsMirrorCup
public import SymPlGH.Paper.Section15StepsBothSidesAssembly

/-!
# Lemma 15.17(a): the cup of `Vᵛ V` is transparent for the passage of the fine classes of columns

On the other side the unit of the host of the dual leg is the cup of the string `Vᵛ V`. The fine classes of columns
pass it unchanged. At one number of rows the product `m_J` of the two letters of the transfer wire, read through the
class averages, commutes with the passages (Lemma 15.52), and the units of the list algebra and of `A` are
transparent, so `m_J^*` of the unit is a transparent vector of `𝒥`, `λ` times the cut diagonal `δ` of `A A`. The
corner cup `∑_s v_s ⊗ u_s` of the two mirror legs is transparent, so the gluing map `Θ_{Vᵛ,V}` carries the cut corner
cup with `δ` in between to a transparent vector, and the contraction of the two letters with `δ` leaves `∑_s |u_s|²`
on the diagonal, the constant `λ`: the image is `λ²` times the cut cup of `Vᵛ V`. Carried by the edge and stripped of
the list coordinate, the cup of `Vᵛ V` cut by `B_L` is transparent for the passage `u'` of the fine classes of
columns, and with Lemma 15.39 the unit of the host of the dual leg is transparent at every place.

* `cornerU_apply`, `lastProd_cornerV_apply`, `firstProd_cornerU_apply`: the corner vectors and the multiplications
  of their letters, for the order `Vᵛ V`;
* `gluingFT_corner_tv`: the gluing map `Θ_{Vᵛ,V}` on `v_s ⊗ ε(z₁ ⊗ z₂) ⊗ u_s`.

Paper: Lemma 15.17(a); Lemma 15.35; Lemma 15.52.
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

section Mirror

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

theorem cornerU_apply (s : T') (g : ListTupC M k) (y : strType q [true]) :
    cornerU M k r s (g, y) = pR g * cornerUR charts y.1 s := by
  rw [cornerU, legThetaTrue_apply, listLeft_pR_mulVecColumn M k r]

/-- **The multiplication of the corner vector `v_s` by `z`**: `(v_s · z)(g, y) = (l(p) z)(g, y) U'_m(y, s)`. -/
theorem lastProd_cornerV_apply (s : T') (z : ListTupC M k × Fin q → ℂ) (g : ListTupC M k) (y : strType q [false]) :
    lastProdColumn M k [] false (cornerV M k r s) z (g, y) =
      (adjLeft (OF) (listL k) pR *ᵥ z) (g, y.1) * star (cornerUR charts y.1 s) := by
  rw [lastProd_applyColumn]
  have h : adjRight (OF) (listL k) ((KK).strCarrier [false]) (fun h => z (h, strLast [] false y)) *
      legThetaColumn M k r false = legThetaColumn M k r false *
        (listRight (OF) (listL k) (fun h => z (h, strLast [] false y)) ⊗ₖ (1 : Matrix T' T' ℂ)) :=
    legTheta_adjRightColumn' M k r false (fun h => z (h, strLast [] false y))
  have e : adjRight (OF) (listL k) ((KK).strCarrier [false]) (fun h => z (h, strLast [] false y)) *ᵥ cornerV M k r s =
      legThetaColumn M k r false *ᵥ tv (listRight (OF) (listL k) (fun h => z (h, strLast [] false y)) *ᵥ pR)
        (Pi.single s 1) := by
    rw [cornerV, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, kronecker_mulVec_tensorVec', Matrix.one_mulVec]
  change (adjRight (OF) (listL k) ((KK).strCarrier [false]) (fun h => z (h, strLast [] false y)) *ᵥ cornerV M k r s)
    (g, y) = _
  rw [e, legThetaFalse_apply, listRight_pR M k r, kron_one_mulVec_apply']
  rfl

/-- **The multiplication of the corner vector `u_s` by `z`**: `(z · u_s)(g, y) = Ū'_m(y, s) (r(p) z)(g, y)`. -/
theorem firstProd_cornerU_apply (s : T') (z : ListTupC M k × Fin q → ℂ) (g : ListTupC M k) (y : strType q [true]) :
    firstProdColumn M k true [] z (cornerU M k r s) (g, y) =
      cornerUR charts y.1 s * (adjRight (OF) (listL k) M.AR pR *ᵥ z) (g, y.1) := by
  rw [firstProd_applyColumn]
  have e : (fun h => cornerU M k r s (h, y)) = cornerUR charts y.1 s • pR := by
    funext h
    rw [cornerU_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- **The gluing map `Θ_{Vᵛ,V}` on `v_s ⊗ ε(z₁ ⊗ z₂) ⊗ u_s`**: the two letters are multiplied by the two letters of
the transfer wire, and the string is cut by the place. -/
theorem gluingFT_corner_tv (s : T') (z₁ z₂ : ListTupC M k × Fin q → ℂ) :
    gluingC M k r [] false true [] *ᵥ tv (tv (cornerV M k r s) (εA *ᵥ tv z₁ z₂)) (cornerU M k r s) =
      returning (KK) (listL k) pR [false, true] *ᵥ fun a =>
        star (cornerUR charts a.2.1 s) * cornerUR charts a.2.2.1 s *
          (transferProjC M k r *ᵥ (εA *ᵥ tv z₁ z₂)) (a.1, (a.2.1, a.2.2.1)) := by
  have hv : returning (KK) (listL k) pR ([] ++ [false]) *ᵥ cornerV M k r s = cornerV M k r s :=
    returning_cornerV M k r s
  have hu : returning (KK) (listL k) pR [true] *ᵥ cornerU M k r s = cornerU M k r s := returning_cornerU M k r s
  rw [gluing_normalColumn, hv, hu, transferProj_concat_mulVecColumn]
  show returning (KK) (listL k) pR [false, true] *ᵥ _ = _
  congr 1
  funext ⟨g, y1, y2, u⟩
  cases u
  refine Eq.trans (strConcat_mulVec_tensorVec_applyColumn M k [false] [true]
    (lastProdColumn M k [] false (cornerV M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁))
    (firstProdColumn M k true [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (cornerU M k r s)) g
    ((y1, (y2, ())) : strType q [false, true])) ?_
  change (adjRight (OF) (listL k) ((KK).strCarrier [false])
      (fun h => firstProdColumn M k true [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (cornerU M k r s) (h, (y2, ()))) *ᵥ
        lastProdColumn M k [] false (cornerV M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁)) (g, (y1, ())) = _
  have hB : (fun h => firstProdColumn M k true [] (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (cornerU M k r s)
      (h, ((y2, ()) : strType q [true]))) = cornerUR charts y2 s •
        (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, y2)) := by
    funext h
    rw [Pi.smul_apply, smul_eq_mul]
    refine (firstProd_cornerU_apply M k r s _ h ((y2, ()) : strType q [true])).trans ?_
    rw [adjRight_adjRight_mulVecColumn]
  rw [hB, adjRight_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hL : adjRight (OF) (listL k) ((KK).strCarrier [false]) (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, y2)) *ᵥ
      lastProdColumn M k [] false (cornerV M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁) =
      lastProdColumn M k [] false (cornerV M k r s) (adjRight (OF) (listL k) M.AR
        (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, y2)) *ᵥ (adjLeft (OF) (listL k) pR *ᵥ z₁)) :=
    (lastProd_adjRight M k [] false (cornerV M k r s) (adjLeft (OF) (listL k) pR *ᵥ z₁)
      (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, y2))).symm
  rw [hL]
  rw [lastProd_cornerV_apply M k r s _ g ((y1, ()) : strType q [false])]
  rw [Matrix.mulVec_mulVec, adjLeft_adjRight_comm, ← Matrix.mulVec_mulVec, adjLeft_adjLeft_mulVecColumn,
    concatGen_mulVec_tensorVec]
  change cornerUR charts y2 s * ((adjRight (OF) (listL k) M.AR
      (fun h => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (h, y2)) *ᵥ (adjLeft (OF) (listL k) pR *ᵥ z₁)) (g, y1) *
        star (cornerUR charts y1 s)) = star (cornerUR charts y1 s) * cornerUR charts y2 s *
      (adjRight (OF) (listL k) M.AR (fun a => (adjRight (OF) (listL k) M.AR pR *ᵥ z₂) (a, y2)) *ᵥ
        (adjLeft (OF) (listL k) pR *ᵥ z₁)) (g, y1)
  ring

end Mirror

section Shore

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR
local notation "KK" => mirrorKindCharts M
local notation "T'" => pair.leftSupport
local notation "εA" => concatGen (listL 1) M.AR (Y := Fin q)
local notation "tv" => Evaluation.Frames.tensorVec

/-- **The unit `𝟙` of the fine classes of columns is transparent for their self-passage `R_R`.** -/
theorem fineSelfR_ones : Transparent (fineSelfR M) (fun _ : T' => (1 : ℂ)) := by
  have hr := M.rightSide.laws.r_unitThrough
  have er : ∀ e d (a' : T'), ∑ l, M.rightSide.r (a', e) (d, l) = if e = d then 1 else 0 := by
    intro e d a'
    have := congrFun (congrFun hr (a', e)) d
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
      onesCol, Matrix.of_apply, Carrier.rightUnitorMat, Carrier.leftUnitorMat, Matrix.conjTranspose_apply,
      Fintype.univ_punit, Finset.sum_singleton] at this
    simpa [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm] using this
  intro a d
  funext a'
  simp only [Matrix.mulVec, dotProduct, mul_one, passageBlock]
  rw [fineSelfR_eq, er a d a']
  split_ifs <;> rfl

/-- **The constants pass the coarse classes of rows through `A_R`.** -/
theorem blockAR_ones :
    passageBlock (M.AR.pass false) (refCC M) (refCC M) *ᵥ (fun _ : Fin q => (1 : ℂ)) = fun _ => 1 := by
  have h : passageBlock (M.AR.pass false) (refCC M) (refCC M) * fineIncidence S.charts.left =
      fineIncidence S.charts.left * passageBlock (M.DR.pass false) (refCC M) (refCC M) := M.fineR_hom false _ _
  have hD : passageBlock (M.DR.pass false) (refCC M) (refCC M) = 1 := by
    rw [M.DR_false]
    exact (coordinateCodeExchange_block (D := Fin (Fintype.card (Fin q) / pair.leftSupport.card))
      (X := pair.leftSupport) (refCC M) (refCC M)).trans (ite_eq_left rfl)
  rw [hD, Matrix.mul_one] at h
  set c := hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) with hc
  have hs : c ≠ 0 := by
    haveI : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := ⟨S.charts.left.referenceClass⟩
    exact hadamardClassScale_ne_zero' _
  have e : (fun _ : Fin q => (1 : ℂ)) = c⁻¹ • (fineIncidence S.charts.left *ᵥ fun _ : T' => (1 : ℂ)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, mul_one, fineIncidence, Matrix.submatrix_apply,
      hadamardClassIncidence, Matrix.of_apply, Equiv.refl_apply]
    rw [Finset.sum_eq_single (S.charts.left.row x).2]
    · simp
      exact (inv_mul_cancel₀ hs).symm
    · intro φ _ hφ; simp [Ne.symm hφ]
    · simp
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h]

/-- **The diagonal of `A A` passes the coarse classes of rows.** -/
theorem blockAAR_cup :
    passageBlock ((M.AR.tensor M.AR).pass false) (refCC M) (refCC M) *ᵥ
        (fun j : Fin q × Fin q => if j.1 = j.2 then (1 : ℂ) else 0) =
      fun j => if j.1 = j.2 then 1 else 0 := by
  have hom := (AL_AL_rightActColumn M).adjoint
  rw [conjTranspose_conjTranspose] at hom
  have h := hom false (refCC M) (refCC M)
  have e : (fun j : Fin q × Fin q => if j.1 = j.2 then (1 : ℂ) else 0) = coordinateCopy (C := Fin q) *ᵥ (fun _ => 1) := by
    funext j
    simp only [coordinateCopy, Matrix.mulVec, dotProduct, mul_one]
    rw [Finset.sum_eq_single j.1]
    · by_cases hj : j.1 = j.2 <;> simp [hj, Prod.ext_iff, eq_comm]
    · intro x _ hx; simp [Prod.ext_iff, Ne.symm hx]
    · simp
  rw [e, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, blockAR_ones]

/-- **The diagonal of the transfer wire at the place**, `p ⊗ δ`. -/
def diagJ : ListTupC M 1 × (Fin q × Fin q) → ℂ := fun a => p1C M a.1 * if a.2.1 = a.2.2 then 1 else 0

theorem transferProj_diagJ : transferProjC M 1 0 *ᵥ diagJ M = diagJ M := by
  have hg : gradR (OF) (listL 1) 0 (refCC M) = listLeft (OF) (listL 1) (p1C M) := by
    rw [gradR_refC]
    exact (placeOne_listLeft (OF) (listL 1) 0 (refCC M) M.flipsL).symm
  rw [transferProj_eqC, show diagJ M = tv (p1C M) (fun j : Fin q × Fin q => if j.1 = j.2 then (1 : ℂ) else 0) from rfl,
    kronecker_mulVec_tensorVec', blockAAR_cup, hg, listLeft_pR_mulVecColumn M 1 0]

variable (hfinC : FinitePowerRays (transportedProjection (transferAmbPassC M 1) (transferRangeProjC M 1 0)))

include hfinC in
/-- **The diagonal of the transfer wire is transparent for the passage of the fine classes of columns**: it is
`λ^{-1} m_J^*` of the unit, and `m_J` commutes with the passages. -/
theorem diagJ_transparent : Transparent (transferPassC M 1 0) (diagJ M) := by
  have hw : Transparent (listPass (OF) (listL 1) (fineSelfR M))
      (tv (p1C M) (fun _ : T' => (1 : ℂ))) :=
    Transparent.successive (exchange_transparent _) (fineSelfR_ones M)
  have hon := transferPassC_onRange M 1 0 hfinC
  have hA := commutesPass_adjoint_of_herm hon.block_herm
    (listPass_blocks_herm (fun a b => ((fineSelfR_magic M).hermitian a b).eq)) (mJv_commutes M 1 0 hfinC)
  have h := hw.map hA
  have e : (mJv M 1 0)ᴴ *ᵥ tv (p1C M) (fun _ : T' => (1 : ℂ)) = lamRColumn pair • diagJ M := by
    rw [mJv, conjTranspose_mul, conjTranspose_mul, transferProj_selfAdjointC, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← transferProj_diagJ M, ← Matrix.mulVec_smul]
    congr 1
    funext ⟨g, j⟩
    simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Evaluation.Frames.tensorVec, Pi.smul_apply, smul_eq_mul, diagJ,
      coordinateCopy, classAvg, Matrix.conjTranspose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]
    obtain ⟨j1, j2⟩ := j
    simp only [apply_ite star, star_star, star_one, star_zero, star_mul', star_lamRColumn, ite_mul, zero_mul, one_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
    rw [Finset.sum_eq_single g (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [ite_true]
    by_cases hj : j1 = j2
    · subst hj
      rw [Finset.sum_eq_single j1 (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [Finset.sum_ite_eq', Finset.sum_ite_eq, lamRColumn, Complex.star_def, map_inv₀]
    · rw [if_neg hj]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [if_neg (fun h => hj (h.1.trans h.2.symm))]
  rw [e] at h
  exact Transparent.of_smul (lamR_ne_zeroColumn (pair := pair)) h

include M in
/-- The diagonal of the corner projection of the mirror leg is `λ`. -/
theorem cornerUR_diag (y : Fin q) : ∑ s : T', star (cornerUR S.charts y s) * cornerUR S.charts y s = lamRColumn pair := by
  have h := R1_leftBlock_out_diagColumn M (refCC M) y
  rw [(cornerProjR_block M).1, cornerZR, Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm]

/-- **The diagonal of the transfer wire is a sum of concatenations.** -/
theorem diagJ_eq_sum : diagJ M = ∑ x : Fin q, εA *ᵥ tv (tv (p1C M) (Pi.single x (1 : ℂ) : Fin q → ℂ))
    (tv ((shoreFamily M).frameUnit (listL 1)) (Pi.single x (1 : ℂ) : Fin q → ℂ)) := by
  funext ⟨g, j1, j2⟩
  rw [Finset.sum_apply]
  simp only [concatGen_mulVec_tensorVec]
  have e : ∀ x : Fin q, (fun a => tv ((shoreFamily M).frameUnit (listL 1)) (Pi.single x (1 : ℂ) : Fin q → ℂ) (a, j2)) =
      ((Pi.single x (1 : ℂ) : Fin q → ℂ) j2) • (shoreFamily M).frameUnit (listL 1) := by
    intro x; funext a; simp [Evaluation.Frames.tensorVec, mul_comm]
  simp only [e, adjRight_smul, adjRight_unit, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j2]
  · simp [diagJ, Evaluation.Frames.tensorVec, Pi.single_apply, eq_comm]
  · intro x _ hx; simp [Pi.single_apply, Ne.symm hx]
  · simp

/-- **The gluing map `Θ_{Vᵛ,V}` carries the corner cup with the diagonal of `𝒥` in between to `λ` times the cut cup
of `Vᵛ V`.** -/
theorem gluing_cornerDiag :
    gluingC M 1 0 [] false true [] *ᵥ (fun p => cornerCupVec M 1 0 (p.1.1, p.2) * diagJ M p.1.2) =
      lamRColumn pair • (returning (KK) (listL 1) (p1C M) [false, true] *ᵥ tv (p1C M) (cupStr (q := q) false)) := by
  set z₁ : Fin q → ListTupC M 1 × Fin q → ℂ := fun x => tv (p1C M) (Pi.single x (1 : ℂ) : Fin q → ℂ) with hz₁
  set z₂ : Fin q → ListTupC M 1 × Fin q → ℂ := fun x =>
    tv ((shoreFamily M).frameUnit (listL 1)) (Pi.single x (1 : ℂ) : Fin q → ℂ) with hz₂
  have hs : (fun p : ((ListTupC M 1 × strType q [false]) × (ListTupC M 1 × (Fin q × Fin q))) ×
      (ListTupC M 1 × strType q [true]) => cornerCupVec M 1 0 (p.1.1, p.2) * diagJ M p.1.2) =
      ∑ s : T', ∑ x : Fin q, tv (tv (cornerV M 1 0 s) (εA *ᵥ tv (z₁ x) (z₂ x))) (cornerU M 1 0 s) := by
    funext ⟨⟨a, j⟩, b⟩
    rw [cornerCupVec_eq, diagJ_eq_sum]
    simp only [Finset.sum_apply, Evaluation.Frames.tensorVec, Finset.sum_mul, Finset.mul_sum, hz₁, hz₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  refine (congrArg (gluingC M 1 0 [] false true [] *ᵥ ·) hs).trans ?_
  simp only [Matrix.mulVec_sum]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun x _ => gluingFT_corner_tv M 1 0 s (z₁ x) (z₂ x)))]
  simp only [← Matrix.mulVec_sum]
  rw [← Matrix.mulVec_smul]
  congr 1
  funext ⟨g, y1, y2, u⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Evaluation.Frames.tensorVec]
  have hq : ∀ s : T', ∑ x : Fin q, star (cornerUR S.charts y1 s) * cornerUR S.charts y2 s *
      (transferProjC M 1 0 *ᵥ (εA *ᵥ tv (z₁ x) (z₂ x))) (g, (y1, y2)) =
      star (cornerUR S.charts y1 s) * cornerUR S.charts y2 s * diagJ M (g, (y1, y2)) := by
    intro s
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_apply, ← Matrix.mulVec_sum, ← diagJ_eq_sum, transferProj_diagJ]
  simp only [hq]
  rw [← Finset.sum_mul]
  have hc : cupStr (q := q) false ((y1, (y2, u)) : strType q [false, true]) = if y1 = y2 then 1 else 0 := rfl
  rw [hc]
  simp only [diagJ]
  by_cases hy : y1 = y2
  · subst hy
    simp only [if_true, mul_one]
    rw [cornerUR_diag M y1]
  · simp [hy]

include hfinC in
/-- **The cup of `Vᵛ V`, cut by the place, is transparent for the passage of the fine classes of columns through the
mirror string** at one number. -/
theorem mirrorCupC_transparent :
    Transparent (stringPassColumn M 1 0 [false, true])
      (returning (KK) (listL 1) (p1C M) [false, true] *ᵥ tv (p1C M) (cupStr (q := q) false)) := by
  have hS := sandwich_transparent (cornerCupVec_transparent M 1 0) (diagJ_transparent M hfinC)
  have hG : CommutesPass (successiveCarrierPassage (successiveCarrierPassage (stringPassColumn M 1 0 [false])
      (transferPassC M 1 0)) (stringPassColumn M 1 0 [true])) (stringPassColumn M 1 0 [false, true])
      (gluingC M 1 0 [] false true []) :=
    stringPass_gluingColumn M 1 0 hfinC Nat.one_pos [] false true []
  have h := hS.map hG
  have h2 : Transparent (stringPassColumn M 1 0 [false, true]) (lamRColumn pair •
      (returning (KK) (listL 1) (p1C M) [false, true] *ᵥ tv (p1C M) (cupStr (q := q) false))) := by
    convert h using 1
    exact (gluing_cornerDiag M).symm
  exact Transparent.of_smul (lamR_ne_zeroColumn (pair := pair)) h2

include M in
/-- **The edge keeps the cup of `Vᵛ V`**: `(Ū ⊗ U) Ω = Ω`. -/
theorem edgeStr_cupT : edgeStr (q := q) D [false, true] *ᵥ cupStr (q := q) false = cupStr (q := q) false := by
  have hU := (edgeLeg_unitary M (D := D) false).2
  funext ⟨i, j, u⟩
  cases u
  have e := congrFun (congrFun hU i) j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at e
  change (∑ x : Fin q × (Fin q × Unit), edgeStr (q := q) D [false, true] (i, j, ()) x *
    (if x.1 = x.2.1 then 1 else 0)) = if i = j then 1 else 0
  rw [← e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [if_true, mul_one]
    rw [Fintype.sum_unique]
    change edgeLeg D false i x * (edgeLeg D true j x * edgeStr (q := q) D [] () default) = _
    have h1 : edgeStr (q := q) D [] () default = 1 := Matrix.one_apply_eq (α := ℂ) (n := Unit) ()
    rw [h1, mul_one]
    change edgeLeg D false i x * (edgeU D) j x = edgeLeg D false i x * star (star ((edgeU D) j x))
    rw [star_star]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

include hfinC in
/-- **The cup of `Vᵛ V`, cut by `B_L`, is transparent for the passage `u'` of the fine classes of columns** through
the string `Vᵛ V` without lists. -/
theorem stripPassC_cupT :
    Transparent (stripPassC M [false, true]) (refBlockL M [false, true] *ᵥ cupStr (q := q) false) := by
  have h1 := mirrorCupC_transparent M hfinC
  have h2 := h1.carry (edgeList_unitary M (listL 1) [false, true]).1
  have hE := (edgeList_unitary M (listL 1) [false, true]).1
  have hR : returning (shoreKindCharts M) (listL 1) (p1C M) [false, true] * edgeList M (listL 1) [false, true] =
      edgeList M (listL 1) [false, true] * returning (KK) (listL 1) (p1C M) [false, true] := by
    rw [returning_edge M (listL 1) (p1C M) [false, true], Matrix.mul_assoc, hE, Matrix.mul_one]
    unfold returning
    rw [mirror_strCarrier]
  have e2 : edgeList M (listL 1) [false, true] *ᵥ (returning (KK) (listL 1) (p1C M) [false, true] *ᵥ
      tv (p1C M) (cupStr (q := q) false)) =
      returning (shoreKindCharts M) (listL 1) (p1C M) [false, true] *ᵥ tv (p1C M) (cupStr (q := q) false) := by
    rw [Matrix.mulVec_mulVec, ← hR, ← Matrix.mulVec_mulVec, edgeList, kronecker_mulVec_tensorVec', Matrix.one_mulVec,
      edgeStr_cupT M]
  rw [e2] at h2
  have hdat := stripThetaC_data M [false, true]
  have h4 := hdat.transparent (by rw [Matrix.mulVec_mulVec, hdat.E_idem]) h2
  rw [Matrix.mulVec_mulVec, hdat.mul_E] at h4
  have e3 : stripThetaC M [false, true] *ᵥ tv (p1C M) (cupStr (q := q) false) =
      refBlockL M [false, true] *ᵥ cupStr (q := q) false := by
    have : tv (p1C M) (cupStr (q := q) false) = listPlaceInsC M (strType q [false, true]) *ᵥ cupStr (q := q) false := by
      funext ⟨z, t⟩
      simp only [Evaluation.Frames.tensorVec, listPlaceInsC, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc]
      rw [← Finset.mul_sum]
      simp [ite_mul, Finset.sum_ite_eq]
    rw [this, Matrix.mulVec_mulVec, stripThetaC, Matrix.mul_assoc, listPlaceInsC_iso, Matrix.mul_one]
  rwa [e3] at h4

variable {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)

include xfer roots conj keep positive d hfinC in
/-- **The unit of the host of the dual leg is transparent for the passage of the fine classes of columns** through
the string `Vᵛ V` returning to the place (7d for the dual leg). -/
theorem colsPass_unitT {N : ℕ} (sort : Fin N → Bool) {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    Transparent (colsPass M sort pc [false, true]) (returning (shoreKindCharts M) sort pc [false, true] *ᵥ
      fun a => cupStr (q := q) false a.2) := by
  set R := returning (shoreKindCharts M) sort pc [false, true] with hRdef
  have ht : Transparent (colListPass M sort [false, true])
      (Evaluation.Frames.tensorVec pc (refBlockL M [false, true] *ᵥ cupStr (q := q) false)) :=
    Transparent.successive (rhoPassR_place_transparent M sort hpc) (stripPassC_cupT M hfinC)
  have ht2 := ht.map (colListPass_returning M xfer roots conj keep positive d hfinC sort hpc [false, true])
  have hdat := colsTheta_data M sort hpc [false, true]
  have h := hdat.transparent (by rw [Matrix.mulVec_mulVec, hdat.E_idem]) ht2
  rw [Matrix.mulVec_mulVec, hdat.E_idem] at h
  have e : R *ᵥ Evaluation.Frames.tensorVec pc (refBlockL M [false, true] *ᵥ cupStr (q := q) false) =
      R *ᵥ (fun a => cupStr (q := q) false a.2) := by
    have h1 : listLeft (shoreFamily M) sort pc *ᵥ (fun _ => 1) = pc := by
      funext z
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact listLeft_rowSum sort pc z
    have hv : (fun a : (shoreFamily M).Tup sort × strType q [false, true] => cupStr (q := q) false a.2) =
        Evaluation.Frames.tensorVec (fun _ => 1) (cupStr (q := q) false) := by
      funext ⟨z, t⟩
      simp only [Evaluation.Frames.tensorVec, one_mul]
    rw [hv, hRdef, returning_place_splitL M hpc [false, true], kronecker_mulVec_tensorVec',
      kronecker_mulVec_tensorVec', (listLeft_isPlace M hpc).2.2, h1, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      refBlockL_idem]
  rwa [e] at h

end Shore

end SymPlGH.Paper.Section15Steps.Corner
