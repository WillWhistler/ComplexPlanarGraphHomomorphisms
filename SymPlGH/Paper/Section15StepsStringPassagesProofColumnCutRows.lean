module

public import SymPlGH.Paper.Section15StepsStringPassagesProofCutRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnLastDiag

@[expose] public section

attribute [local simp] Function.swap

/-!
# Section 15.11, Lemma 15.38 (7f) on the other side: a coordinate of the last letter compressed by the cut

The two sides exchanged (Lemma 15.39): on `𝒩 ⊗ Z`, `Z = Z₀ B` a mirror string with last letter `B` one of
`V_(R,-1)`, `V_(R,1)`, the cut `r(p)` at `p = γ_𝔩(e_{rsup})` compresses the indicator `D_x` of the last coordinate to
`λ' H'_{col(x)}`, `λ' = |T|/q` and `H'_ψ` the indicator of a fine class of columns (15.cutrows).

* `ALBlockRef_eqColumn`: the entry at `(rsup, rsup)` of the passage of `C_L` through `A'` is
  `λ' [col y = col x]`;
* `Lv_AL_rightActColumn`, `AL_AL_rightActColumn`, `leg_AL_rightActColumn`: the pointwise products with `A'`;
* `strLastMul_homColumn`, `adjRight_lastInd_adjRightColumn`: `r(p) D_x r(p) = λ' H'_{col(x)} r(p)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Codes SymPlGH.TwoSorted
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace Corner

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)

local notation "OF" => outerCodeFamily _ _ M.hL M.hR

/-- **The pointwise product `V_(R,1) ⊗ A' → V_(R,1)` is natural for both outer codes.** -/
theorem Lv_AL_rightActColumn : Carrier.Hom (M.Rv.tensor M.AR) M.Rv (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPR, gramPR⟩ := charts.leftForm.chargedSourceTransport_support M.hadamard.transpose
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.Rv_false, M.AR_false]
    have e := carrierPowerPassage_copyProduct _ normalPR gramPR ((period - 1) * (period - 1)) ((period - 1) * 0)
    dsimp only at e
    rw [show (period - 1) * (period - 1) + (period - 1) * 0 = (period - 1) * (period - 1) by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.Rv_true, M.AR_true]
    have e := carrierPowerPassage_copyProduct charts.right.chargedPassage entR.normal entR.magic (period - 1) 0
    dsimp only at e
    rw [add_zero] at e
    exact e

/-- **The pointwise product `A' ⊗ A' → A'` is natural for both outer codes.** -/
theorem AL_AL_rightActColumn : Carrier.Hom (M.AR.tensor M.AR) M.AR (coordinateCopy (C := Fin q))ᴴ := by
  obtain ⟨entR, -⟩ := pair.complexEntrance_of_cyclic C finite charts
  obtain ⟨normalPR, gramPR⟩ := charts.leftForm.chargedSourceTransport_support M.hadamard.transpose
  apply Carrier.hom_of_pass
  intro s
  cases s
  · rw [Carrier.tensor_pass, M.AR_false]
    have e := carrierPowerPassage_copyProduct _ normalPR gramPR ((period - 1) * 0) ((period - 1) * 0)
    dsimp only at e
    rw [show (period - 1) * 0 + (period - 1) * 0 = (period - 1) * 0 by ring] at e
    exact e
  · rw [Carrier.tensor_pass, M.AR_true]
    have e := carrierPowerPassage_copyProduct charts.right.chargedPassage entR.normal entR.magic 0 0
    dsimp only at e
    rw [add_zero] at e
    exact e

/-- **The pointwise product of a leg with `A` is natural.** -/
theorem leg_AL_rightActColumn (b : Bool) :
    Carrier.Hom (((mirrorKindCharts M).legCarrier b).tensor M.AR) ((mirrorKindCharts M).legCarrier b)
      (coordinateCopy (C := Fin q))ᴴ := by
  cases b
  · exact Lv_AL_rightActColumn M
  · exact M.rightActR_hom

/-- The number of the coordinates in a fine class of columns: `n_L λ' = 1`. -/
theorem sum_rowIndicatorColumn (φ : pair.leftSupport) :
    lamRColumn pair * ∑ z : Fin q, (if (charts.left.row z).2 = φ then (1 : ℂ) else 0) = 1 := by
  have hsum : ∑ z : Fin q, (if (charts.left.row z).2 = φ then (1 : ℂ) else 0) =
      ((Fintype.card (Fin q) / pair.leftSupport.card : ℕ) : ℂ) := by
    rw [← Equiv.sum_comp charts.left.row.symm (fun z => if (charts.left.row z).2 = φ then (1 : ℂ) else 0)]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq']
  have hc := Fintype.card_congr charts.left.row
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
  have hq : (q : ℂ) ≠ 0 := by
    obtain ⟨s⟩ := (inferInstance : Nonempty pair.leftSupport)
    have : 0 < q := Fin.pos s.1
    exact_mod_cast this.ne'
  rw [hsum, lamRColumn, Fintype.card_fin]
  have hc' : (q : ℂ) = ((q / pair.leftSupport.card : ℕ) : ℂ) * (pair.leftSupport.card : ℂ) := by
    exact_mod_cast hc
  field_simp
  rw [hc']; ring

/-- **(15.cutrows)**: the entry at `(rsup, rsup)` of the passage of `C_L` through `A'` is the normalized
incidence of the fine classes of columns, `B_{y x} = λ' [col y = col x]`. -/
theorem ALBlockRef_eqColumn (y x : Fin q) :
    passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass y x =
      lamRColumn pair * (if (charts.left.row y).2 = (charts.left.row x).2 then 1 else 0) := by
  set B := passageBlock (M.AR.pass false) charts.left.referenceClass charts.left.referenceClass with hB
  set Pm : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun y x => lamRColumn pair * (if (charts.left.row y).2 = (charts.left.row x).2 then 1 else 0) with hPm
  have hBh : Bᴴ = B := ((M.AR.magic false).hermitian _ _).eq
  have hBB : B * B = B := by
    have h := (M.AR.magic false).rowProduct charts.left.referenceClass charts.left.referenceClass
      charts.left.referenceClass
    split_ifs at h with hh
    · exact h
    · exact absurd rfl hh
  have hBP : B * Pm = Pm := by
    ext y x
    have e := congrFun (colIndicator_transparent M charts.left.referenceClass charts.left.referenceClass
      (charts.left.row x).2) y
    split_ifs at e with hh
    swap
    · exact absurd rfl hh
    simp only [Matrix.mulVec, dotProduct] at e
    have e' : ∑ j, B y j * (if (charts.left.row j).2 = (charts.left.row x).2 then (1 : ℂ) else 0) =
        if (charts.left.row y).2 = (charts.left.row x).2 then 1 else 0 := e
    simp only [Matrix.mul_apply, hPm, Matrix.of_apply]
    rw [← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hPh : Pmᴴ = Pm := by
    ext y x
    simp only [hPm, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_lamRColumn]
    by_cases h : (charts.left.row x).2 = (charts.left.row y).2
    · rw [if_pos h, if_pos h.symm]; simp
    · rw [if_neg h, if_neg (Ne.symm h)]; simp
  have hPB : Pm * B = Pm := by
    have := congrArg conjTranspose hBP
    rwa [conjTranspose_mul, hBh, hPh] at this
  have hPP : Pm * Pm = Pm := by
    ext y x
    simp only [Matrix.mul_apply, hPm, Matrix.of_apply]
    have hs := sum_rowIndicatorColumn (charts := charts) (charts.left.row x).2
    calc ∑ z, lamRColumn pair * (if (charts.left.row y).2 = (charts.left.row z).2 then 1 else 0) *
          (lamRColumn pair * (if (charts.left.row z).2 = (charts.left.row x).2 then 1 else 0))
        = lamRColumn pair * (if (charts.left.row y).2 = (charts.left.row x).2 then 1 else 0) *
          (lamRColumn pair * ∑ z : Fin q, (if (charts.left.row z).2 = (charts.left.row x).2 then (1 : ℂ) else 0)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases h1 : (charts.left.row z).2 = (charts.left.row x).2
          · by_cases h2 : (charts.left.row y).2 = (charts.left.row x).2
            · rw [if_pos (h2.trans h1.symm), if_pos h1, if_pos h2]
            · rw [if_neg (fun h => h2 (h.trans h1)), if_pos h1, if_neg h2]
          · rw [if_neg h1]; ring
      _ = _ := by rw [hs, mul_one]
  have hD : (B - Pm) * (B - Pm) = B - Pm := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hBB, hBP, hPB, hPP]; abel
  have hDh : (B - Pm)ᴴ = B - Pm := by rw [conjTranspose_sub, hBh, hPh]
  have htr : (B - Pm).trace = 0 := by
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h := AL_rightBlock_out_diagColumn M charts.left.referenceClass x
    simp only [Matrix.diag_apply, Matrix.sub_apply, hB, hPm, Matrix.of_apply]
    rw [h]
    simp
  have hz : B - Pm = 0 := by
    apply (trace_conjTranspose_mul_self_eq_zero_iff).mp
    rw [hDh, hD, htr]
  have := congrFun (congrFun (sub_eq_zero.mp hz) y) x
  rw [this, hPm, Matrix.of_apply]

/-- **The product of the last letter with `A` is natural.** -/
theorem strLastMul_homColumn (b : Bool) : ∀ S₀ : List Bool,
    Carrier.Hom (((mirrorKindCharts M).strCarrier (S₀ ++ [b])).tensor M.AR) ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
      (strLastMul q S₀ b)
  | [] => by
    have h := hom_unitDummyMul (leg_AL_rightActColumn M b)
    have e : strLastMul q [] b = unitDummyMul (coordinateCopy (C := Fin q))ᴴ := by
      ext ⟨y, u⟩ ⟨⟨y', u'⟩, a⟩
      cases u; cases u'
      change (if ((y, ()) : Fin q × Unit) = (y', ()) ∧ y' = a then (1 : ℂ) else 0) =
        star (coordinateCopy (C := Fin q) (y', a) y)
      by_cases h1 : y = y'
      · subst h1
        by_cases h2 : y = a
        · subst h2; simp [coordinateCopy]
        · have h2' : a ≠ y := Ne.symm h2
          simp [coordinateCopy, h2, h2']
      · have h1' : y' ≠ y := Ne.symm h1
        simp [coordinateCopy, h1, h1']
    rw [e]; exact h
  | a :: S₀ => by
    have h := hom_leftMul ((mirrorKindCharts M).legCarrier a) (strLastMul_homColumn b S₀)
    have e : strLastMul q (a :: S₀) b = leftMul (strLastMul q S₀ b) := by
      ext ⟨y, z⟩ ⟨⟨y', z'⟩, x⟩
      change (if ((y, z) : Fin q × strType q (S₀ ++ [b])) = (y', z') ∧ strLast S₀ b z' = x then (1 : ℂ) else 0) =
        (if y = y' then 1 else 0) * (if z = z' ∧ strLast S₀ b z' = x then 1 else 0)
      by_cases h1 : y = y' <;> simp [h1]
    rw [e]; exact h

/-- **The indicator `H'_ψ` of a fine class of columns at the last letter** of `S₀ b`. -/
def lastRowIndColumn (S₀ : List Bool) (b : Bool) (φ : pair.leftSupport) :
    Matrix (strType q (S₀ ++ [b])) (strType q (S₀ ++ [b])) ℂ :=
  Matrix.diagonal fun z => if (charts.left.row (strLast S₀ b z)).2 = φ then 1 else 0

theorem sum_lastIndColumn (S₀ : List Bool) (b : Bool) (φ : pair.leftSupport) :
    ∑ y : Fin q, (if (charts.left.row y).2 = φ then (1 : ℂ) else 0) • lastInd S₀ b y = lastRowIndColumn (charts := charts) S₀ b φ := by
  ext z z'
  simp only [Matrix.sum_apply, Matrix.smul_apply, lastInd, lastRowIndColumn, Matrix.diagonal_apply, smul_eq_mul]
  by_cases h : z = z'
  · subst h
    simp [Finset.sum_ite_eq']
  · simp [h]

variable (k : ℕ) (r : Fin k)

/-- **(35b)**: on `𝒩 ⊗ S₀ b`, the cut `r(p)` after the string compresses the indicator `D_x` of the last
coordinate to `λ` times the indicator of its fine class of columns: `r(p) D_x r(p) = λ' H'_{col(x)} r(p)`. -/
theorem adjRight_lastInd_adjRightColumn (S₀ : List Bool) (b : Bool) (x : Fin q) :
    adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listL k) r charts.left.referenceClass) *
      ((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastInd S₀ b x) *
      adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listL k) r charts.left.referenceClass) =
    lamRColumn pair • (((1 : Matrix (ListTupC M k) (ListTupC M k) ℂ) ⊗ₖ lastRowIndColumn (charts := charts) S₀ b (charts.left.row x).2) *
      adjRight (OF) (listL k) ((mirrorKindCharts M).strCarrier (S₀ ++ [b]))
        (placeOne (OF) (listL k) r charts.left.referenceClass)) := by
  rw [← strLastMul_insCol, adjRight_mul_insCol_adjRight (listL k) r charts.left.referenceClass (strLastMul_homColumn M b S₀),
    ← sum_lastIndColumn, kronecker_sum_right, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [strLastMul_insCol, Matrix.kronecker_smul, Matrix.smul_mul, smul_smul]
  congr 1
  exact ALBlockRef_eqColumn M y x

end Corner

end SymPlGH.Paper.Section15Steps
