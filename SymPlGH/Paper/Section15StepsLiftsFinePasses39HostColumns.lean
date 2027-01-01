module

public import SymPlGH.Paper.Section15StepsLiftsFinePasses39HostRows
public import SymPlGH.Paper.Section15StepsStringPassagesProofColumnMixed

/-!
# Section 15.11, Lemma 15.43(i): the fine classes of columns pass the product of the host

The fine classes of columns pass the host `E = (V Vᵛ)^c` through the host `Z' ⊆ End(V_(R,-1))` of the mirror leg
(Lemma 15.35 on the other side), carried to `V Vᵛ` by the edge: the chart is `Γ' = (U ⊗ Ū) G'`. The edge is unitary,
so the cap of the two middle letters commutes with it (`capMid_edge`), and on two copies of `Γ'` the cap is
`b^{1/2} Γ' m_{Z'}` (`capMid_chartC`). The passage of the fine classes of columns through the string `V Vᵛ` is `c_{Z'}`
read through `Γ'` (`stripPassC_host`, `colsPass_host`), and as for the rows the passage through the host passes its
product (`colsPass_hostProduct`).

* `chartC`, `chartC_hom`, `hostZPassR_hom`: the chart `Γ'` and the passage `c_{Z'}` are maps of carriers;
* `capMid_edge`, `chartPairOf_mul`, `capMid_chartC`;
* `stripPassC_host`: for `V Vᵛ` the passage `u'` is `c_{Z'}`, read through `Γ'`;
* `hostCutChartAtC`, `hostCutChartAtC_coiso`, `colsPass_host`: the same with the lists of both kinds, at a place;
* `colsPass_hostProduct`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section ColumnsChart

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

namespace Corner

/-- **The chart of the host of the mirror leg carried to `V Vᵛ` by the edge**: `Γ' = (U ⊗ Ū) G'`. -/
abbrev chartC (_M : pair.ShoreMatrices C finite S.charts) : Matrix (strType q [true, false]) (pair.leftSupport × Fin q) ℂ :=
  edgeStr D [true, false] * (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id

/-- The product of the host of the mirror leg. -/
abbrev hostMulC : Matrix (pair.leftSupport × Fin q) ((pair.leftSupport × Fin q) × (pair.leftSupport × Fin q)) ℂ :=
  Structure.openedMul (coordinateCopy (C := pair.leftSupport))ᴴ M.rightSide.u (coordinateCopy (C := Fin q))ᴴ

theorem hostZChartR_sub_eq :
    (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id =
      (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) * hostZChartR S.charts :
        Matrix (strType q [true, false]) (pair.leftSupport × Fin q) ℂ) := by
  ext ⟨y1, y2, u⟩ w
  cases u
  change hostZChartR S.charts (y1, y2) w =
    ∑ x : Fin q × Fin q, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) (y1, (y2, ())) x *
      hostZChartR S.charts x w
  rw [Finset.sum_eq_single (y1, y2)]
  · simp [strRightUnit]
  · rintro ⟨a, b⟩ _ hab
    by_cases ha : y1 = a
    · have hb : ¬ y2 = b := fun hb => hab (by rw [← ha, ← hb])
      simp [strRightUnit, Matrix.one_apply, hb]
    · simp [strRightUnit, ha]
  · simp

/-- **The chart `Γ'` is a map of carriers** into the string `V Vᵛ`. -/
theorem chartC_hom :
    Carrier.Hom (M.DR.tensor M.AL) ((shoreKindCharts M).strCarrier [true, false]) (chartC M) := by
  have hK : Carrier.Hom (M.R1.tensor M.Rv) (mirrorStr M [true, false])
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) :=
    (Carrier.Hom.id M.R1).kron (hom_strRightUnit M.Rv)
  change Carrier.Hom _ _ (edgeStr D [true, false] * (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id)
  rw [hostZChartR_sub_eq]
  exact (M.chartR_hom.comp hK).comp (edgeStr_hom M [true, false])

/-- **The passage `c_{Z'}` of the fine classes of columns through the host of the mirror leg is a map of carriers.** -/
theorem hostZPassR_hom :
    Carrier.Hom (M.DR.tensor (M.DR.tensor M.AL)) ((M.DR.tensor M.AL).tensor M.DR) (hostZPassR M) := by
  rw [show hostZPassR M = sideHostPass M.rightSide from rfl, sideHostPass_eq_successive]
  exact Carrier.Hom.successive M.RR_hom M.fourCycleR_hom

variable (D) in
/-- The edge on two copies of `V Vᵛ`, on `V Vᵛ V Vᵛ`. -/
abbrev edgePair : Matrix (strType q [true, false, true, false]) (strType q [true, false, true, false]) ℂ :=
  (edgeStr D [true, false] ⊗ₖ edgeStr D [true, false]).submatrix
    (strAppendEquiv [true, false] [true, false]) (strAppendEquiv [true, false] [true, false])

variable (D) in
/-- The edge on `End(V) = V ⊗ Vᵛ`, `X ↦ U X U^*`. -/
abbrev edgeEnd : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ := edgeLeg D true ⊗ₖ edgeLeg D false

theorem edgeStr_end : edgeStr (q := q) D [true, false] = (edgeEnd D).submatrix hostStrEquiv hostStrEquiv := by
  ext ⟨a, b, u⟩ ⟨c, d, u'⟩
  change edgeLeg D true a c * (edgeLeg D false b d * (1 : Matrix (strType q []) (strType q []) ℂ) u u') =
    edgeLeg D true a c * edgeLeg D false b d
  rw [Matrix.one_apply, if_pos (Subsingleton.elim _ _), mul_one]

theorem edgePair_end : edgePair (q := q) D = (edgeEnd D ⊗ₖ edgeEnd D).submatrix hostPairEquiv hostPairEquiv := by
  rw [edgePair, edgeStr_end]
  ext ⟨a, b, c, d, u⟩ ⟨a', b', c', d', u'⟩
  rfl

include M in
/-- **The cap of the two middle letters commutes with the edge**, the edge being unitary. -/
theorem capMid_edge : capMidStr q * edgePair (q := q) D = edgeStr D [true, false] * capMidStr q := by
  have hU := (edgeLeg_unitary M (D := D) true).1
  rw [capMidStr_eq, edgePair_end, edgeStr_end, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  ext ⟨i, k⟩ ⟨⟨a, b⟩, ⟨c, d⟩⟩
  have hbc := congrFun (congrFun hU b) c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hbc
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, capMatrix_apply, kroneckerMap_apply, ite_and, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  have e : ∀ x, edgeLeg D false x b = star (edgeLeg D true x b) := fun x => rfl
  calc ∑ x, edgeLeg D true i a * edgeLeg D false x b * (edgeLeg D true x c * edgeLeg D false k d)
      = edgeLeg D true i a * edgeLeg D false k d * ∑ x, star (edgeLeg D true x b) * edgeLeg D true x c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [e x]; ring
    _ = _ := by rw [hbc]; split_ifs <;> simp

/-- A map of `V Vᵛ` on each of two copies, on `V Vᵛ V Vᵛ`. -/
abbrev pairMapOf (A : Matrix (strType q [true, false]) (strType q [true, false]) ℂ) :
    Matrix (strType q [true, false, true, false]) (strType q [true, false, true, false]) ℂ :=
  (A ⊗ₖ A).submatrix (strAppendEquiv [true, false] [true, false]) (strAppendEquiv [true, false] [true, false])

/-- Two copies of a chart moved by a map of each copy. -/
theorem chartPairOf_mul {Zt : Type} [Fintype Zt] [DecidableEq Zt] (A : Matrix (strType q [true, false]) (strType q [true, false]) ℂ)
    (B : Matrix (strType q [true, false]) Zt ℂ) :
    chartPairOf (A * B) = pairMapOf A * chartPairOf B := by
  simp only [chartPairOf, pairMapOf]
  rw [Matrix.submatrix_mul_equiv, ← mul_kronecker_mul]

/-- **The cap of the two middle letters on two copies of the chart `Γ'`** is `b^{1/2} Γ' m_{Z'}`. -/
theorem capMid_chartC :
    capMidStr q * chartPairOf (chartC M) = chartUnitScale (Fin q) pair.leftSupport • (chartC M * hostMulC M) := by
  rw [chartC, chartPairOf_mul, ← Matrix.mul_assoc]
  rw [capMid_edge M, Matrix.mul_assoc,
    capMid_chart_of (hostZChartR S.charts) (hostMulC M) _ M.shoreScaleR_ne M.rightSide.chart_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

/-- The insertion of the place of one number of rows commutes with every map of the string beside it. -/
theorem listPlaceInsC_adj_kron {X : Type} [Fintype X] [DecidableEq X] (e : Matrix X X ℂ) :
    (listPlaceInsC M X)ᴴ * ((1 : Matrix (ListTupC M 1) (ListTupC M 1) ℂ) ⊗ₖ e) = e * (listPlaceInsC M X)ᴴ := by
  ext x ⟨z, t⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single z, Finset.sum_eq_single x]
  · simp only [Matrix.conjTranspose_apply, listPlaceInsC, Matrix.of_apply, kroneckerMap_apply, Matrix.one_apply,
      if_true, mul_one, one_mul, star_mul']
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp [mul_comm]
  · intro b _ hb
    simp only [Matrix.conjTranspose_apply, listPlaceInsC, Matrix.of_apply, if_neg hb, mul_zero, star_zero, zero_mul]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun t' _ => by
      simp only [kroneckerMap_apply, Matrix.one_apply, if_neg hb, zero_mul, mul_zero]
  · simp

theorem hostStrChartC_one_ins :
    hostStrChartC M 1 0 * listPlaceInsC M (pair.leftSupport × Fin q) =
      listPlaceInsC M (strType q [true, false]) * (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id := by
  ext ⟨z, t⟩ w
  have hp0 := congrFun (listLeft_pR_mulVecColumn M 1 0) z
  simp only [Matrix.mulVec, dotProduct] at hp0
  have hp : ∑ x, listLeft (outerCodeFamily _ _ M.hL M.hR) (listL 1) (placeC M 1 0) z x * p1C M x = p1C M z := hp0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hostStrChartC, kroneckerMap_apply, listPlaceInsC, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← hp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z' _ => ?_
  ring

/-- **The host fills the cut of `V Vᵛ` at the reference class of rows**: `B_L = Γ' Γ'^*`. -/
theorem refBlockL_host : refBlockL M [true, false] = chartC M * (chartC M)ᴴ := by
  set K : Matrix (strType q [true, false]) (Fin q × Fin q) ℂ :=
    (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q) with hK
  have hKh : Carrier.Hom (M.R1.tensor M.Rv) (mirrorStr M [true, false]) K :=
    (Carrier.Hom.id M.R1).kron (hom_strRightUnit M.Rv)
  have hKK : K * Kᴴ = 1 := by
    change ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q)) *
      ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ strRightUnit (Fin q))ᴴ = (1 : Matrix (Fin q × (Fin q × Unit)) _ ℂ)
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, strRightUnit_coiso,
      Matrix.one_kronecker_one]
  have hEE := (edgeStr_unitary M (D := D) [true, false]).2
  have hE := edgeStr_hom M (D := D) [true, false] false (refCC M) (refCC M)
  have hb := hKh false (refCC M) (refCC M)
  have hG := blockHost_eqC M
  have hC : chartC M = edgeStr D [true, false] * (K * hostZChartR S.charts) := by
    show edgeStr D [true, false] * (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id = _
    congr 1
    exact hostZChartR_sub_eq
  rw [refBlockL_eq, hC]
  calc passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass false) (refCC M) (refCC M)
      = passageBlock (((shoreKindCharts M).strCarrier [true, false]).pass false) (refCC M) (refCC M) *
          (edgeStr D [true, false] * (edgeStr D [true, false])ᴴ) := by rw [hEE, Matrix.mul_one]
    _ = edgeStr D [true, false] * (passageBlock ((mirrorStr M [true, false]).pass false) (refCC M) (refCC M) *
          (K * Kᴴ)) * (edgeStr D [true, false])ᴴ := by
        rw [hKK, Matrix.mul_one, ← Matrix.mul_assoc, hE, Matrix.mul_assoc]
    _ = edgeStr D [true, false] * (K * (blockHostC M * Kᴴ)) * (edgeStr D [true, false])ᴴ := by
        rw [← Matrix.mul_assoc _ K, hb]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hG]
        simp only [conjTranspose_mul, Matrix.mul_assoc]

end Corner

end ColumnsChart


section ColumnsHost

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  (hfinC : FinitePowerRays (transportedProjection (Corner.transferAmbPassC M 1) (Corner.transferRangeProjC M 1 0)))

namespace Corner

include hfinC in
/-- **For `V Vᵛ` the passage `u'` of the fine classes of columns is the passage `c_{Z'}` of the host of the mirror
leg**, read through the chart `Γ'`. -/
theorem stripPassC_host :
    stripPassC M [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ chartC M) =
      (chartC M ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * hostZPassR M := by
  have hc : CommutesPass (colCut M [true, false]) (stripPassC M [true, false]) (stripThetaC M [true, false]) :=
    (stripThetaC_data M [true, false]).commutes (colCut_laws M hfinC [true, false]).1.commutesPass_proj
  have hh := stringPass_hostColumn M 1 0 hfinC Nat.one_pos
  unfold StringPassagesHostC at hh
  unfold CommutesPass at hc
  set E := edgeList M (listL 1) [true, false] with hEdef
  set H := hostStrChartC M 1 0 with hHdef
  set Gs := (hostZChartR S.charts).submatrix (hostStrEquiv (q := q)) id with hGsdef
  obtain ⟨hEi, -⟩ := edgeList_unitary M (listL 1) [true, false]
  have hEH : colCut M [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (E * H)) =
      ((E * H) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        listPass (outerCodeFamily _ _ M.hL M.hR) (listL 1) (hostZPassR M) := by
    rw [colCut, carryPass, Matrix.mul_assoc, ← oneKron_mul_oneKron, ← Matrix.mul_assoc ((1 : Matrix pair.leftSupport _ ℂ) ⊗ₖ Eᴴ),
      oneKron_mul_oneKron, hEi, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, hh, ← Matrix.mul_assoc, kronOne_mul_kronOne]
  have hRH : returning (shoreKindCharts M) (listL 1) (p1C M) [true, false] * (E * H) = E * H := by
    have h2 := returning_hostStrChartColumn M 1 0
    change returnProj _ (listL 1) ((mirrorKindCharts M).strCarrier [true, false]) _ * H = H at h2
    rw [mirror_strCarrier] at h2
    rw [returning_edge M (listL 1) (p1C M) [true, false], ← hEdef, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hEi,
      Matrix.one_mul, Matrix.mul_assoc]
    exact congrArg (E * ·) h2
  have hJ := listPlaceInsC_iso M (strType q [true, false])
  have hG : stripThetaC M [true, false] * (E * H) * listPlaceInsC M (pair.leftSupport × Fin q) = chartC M := by
    have e1 : stripThetaC M [true, false] * (E * H) = (listPlaceInsC M (strType q [true, false]))ᴴ * (E * H) := by
      calc stripThetaC M [true, false] * (E * H)
          = (listPlaceInsC M (strType q [true, false]))ᴴ *
              (listPlaceInsC M (strType q [true, false]) * refBlockL M [true, false] *
                (listPlaceInsC M (strType q [true, false]))ᴴ * (E * H)) := by
            simp only [stripThetaC, ← Matrix.mul_assoc]
            rw [hJ, Matrix.one_mul]
        _ = _ := by rw [← returning_oneC, hRH]
    rw [e1, ← Matrix.mul_assoc, hEdef, edgeList, listPlaceInsC_adj_kron, Matrix.mul_assoc, Matrix.mul_assoc,
      hostStrChartC_one_ins, ← Matrix.mul_assoc _ (listPlaceInsC M _), hJ, Matrix.one_mul]
  have hZ : listPass (outerCodeFamily _ _ M.hL M.hR) (listL 1) (hostZPassR M) *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ listPlaceInsC M (pair.leftSupport × Fin q)) =
      (listPlaceInsC M (pair.leftSupport × Fin q) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        hostZPassR M := by
    have : CommutesPass (hostZPassR M) (listPass (outerCodeFamily _ _ M.hL M.hR) (listL 1) (hostZPassR M))
        (listPlaceInsC M (pair.leftSupport × Fin q)) := by
      rw [commutesPass_iff_block]
      intro a b
      rw [passageBlock_listPass]
      ext ⟨z, x⟩ y
      simp only [Matrix.mul_apply, kroneckerMap_apply, listPlaceInsC, Matrix.of_apply, Matrix.one_apply,
        Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero]
      ring
    exact this
  calc stripPassC M [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ chartC M)
      = stripPassC M [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ stripThetaC M [true, false]) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (E * H)) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ listPlaceInsC M (pair.leftSupport × Fin q)) := by
        rw [← hG, ← oneKron_mul_oneKron, ← oneKron_mul_oneKron]; simp only [Matrix.mul_assoc]
    _ = (stripThetaC M [true, false] ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          (colCut M [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (E * H))) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ listPlaceInsC M (pair.leftSupport × Fin q)) := by
        rw [hc]; simp only [Matrix.mul_assoc]
    _ = (stripThetaC M [true, false] ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          ((E * H) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          (listPass (outerCodeFamily _ _ M.hL M.hR) (listL 1) (hostZPassR M) *
            ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ listPlaceInsC M (pair.leftSupport × Fin q))) := by
        rw [hEH]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hZ, ← Matrix.mul_assoc, kronOne_mul_kronOne, kronOne_mul_kronOne, ← hG]

end Corner

end ColumnsHost

section ColumnsProduct

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : SymPlGH.Evaluation.Odd.Fine.FineCodeData M.X S.charts.right S.charts.left)
  (hfinC : FinitePowerRays (transportedProjection (Corner.transferAmbPassC M 1) (Corner.transferRangeProjC M 1 0)))
  {N : ℕ} (sort : Fin N → Bool)

namespace Corner

/-- **The chart of the host cut by the place on the side of the columns**: `J' = l(p_c) r(p_c) (L_{p_c} ⊗ Γ')`. -/
abbrev hostCutChartAtC (pc : (shoreFamily M).Tup sort → ℂ) :
    Matrix ((shoreFamily M).Tup sort × strType q [true, false]) ((shoreFamily M).Tup sort × (pair.leftSupport × Fin q)) ℂ :=
  returning (shoreKindCharts M) sort pc [true, false] * (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M)

/-- **The chart `J'` maps onto the string returning to the place**: `J' J'^* = l(p_c) r(p_c)`. -/
theorem hostCutChartAtC_coiso {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostCutChartAtC M sort pc * (hostCutChartAtC M sort pc)ᴴ = returning (shoreKindCharts M) sort pc [true, false] := by
  obtain ⟨hLh, hLL, -⟩ := listLeft_isPlace M hpc
  have hH : (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M) * (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M)ᴴ =
      listLeft (shoreFamily M) sort pc ⊗ₖ refBlockL M [true, false] := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hLh, hLL, ← refBlockL_host]
  have hRH : returning (shoreKindCharts M) sort pc [true, false] *
      (listLeft (shoreFamily M) sort pc ⊗ₖ refBlockL M [true, false]) =
        returning (shoreKindCharts M) sort pc [true, false] := by
    rw [returning_place_splitL M hpc, ← mul_kronecker_mul, hLL, Matrix.mul_assoc, refBlockL_idem]
  unfold hostCutChartAtC
  rw [conjTranspose_mul, returning_herm M hpc, Matrix.mul_assoc, ← Matrix.mul_assoc (listLeft _ sort pc ⊗ₖ chartC M),
    hH, ← Matrix.mul_assoc, hRH, returning_idem' M hpc]

include xfer roots conj keep positive d hfinC in
/-- **For `V Vᵛ` the passage of the fine classes of columns through the string returning to the place is the passage
`c_{Z'}` of the host of the mirror leg**, read through the chart `J'`, the lists being passed by `ρ'`. -/
theorem colsPass_host {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    colsPass M sort pc [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ hostCutChartAtC M sort pc) =
      (hostCutChartAtC M sort pc ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        mixedListPassColumn M sort (hostZPassR M) := by
  have ht := rhoPassR_place_transparent M sort hpc
  have hLρ : CommutesPass (listRhoPass (shoreFamily M) sort M.DR) (listRhoPass (shoreFamily M) sort M.DR)
      (listLeft (shoreFamily M) sort pc) := by
    rw [listLeft_eq_frameMul]
    exact (commutesPass_vecInsL ht).passComp (rhoPass_mul _ _ _)
  have hG : CommutesPass (hostZPassR M) (stripPassC M [true, false]) (chartC M) := stripPassC_host M hfinC
  have hH : CommutesPass (mixedListPassColumn M sort (hostZPassR M)) (colListPass M sort [true, false])
      (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M) := hLρ.passKron hG
  have hR := colListPass_returning M xfer roots conj keep positive d hfinC sort hpc [true, false]
  unfold CommutesPass at hH hR
  have hh := returning_herm M hpc [true, false]
  have hi := returning_idem' M hpc [true, false]
  set R := returning (shoreKindCharts M) sort pc [true, false]
  have e : colsPass M sort pc [true, false] = (R ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
      colListPass M sort [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R) := by
    rw [colsPass, thetaPass, inv_one, one_smul, hh]
  unfold hostCutChartAtC
  rw [e, ← oneKron_mul_oneKron, ← kronOne_mul_kronOne]
  calc (R ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * colListPass M sort [true, false] *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R) *
        (((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M)))
      = (R ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          (colListPass M sort [true, false] * ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R)) *
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R)
          ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ R), oneKron_mul_oneKron, hi]
    _ = (R ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) * (R ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
          (colListPass M sort [true, false] *
            ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ (listLeft (shoreFamily M) sort pc ⊗ₖ chartC M))) := by
        rw [hR]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [kronOne_mul_kronOne, hi, hH, ← Matrix.mul_assoc]

/-- **The product of the host read through the chart `Γ'`**: `m_E = b^{1/2} J' (1 ⊗ m_{Z'}) ε_{Z'} (J'^* ⊗ J'^*)`. -/
theorem hostMul_chartC {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    hostMul M sort pc = chartUnitScale (Fin q) pair.leftSupport •
      (hostCutChartAtC M sort pc *
        (((1 : Matrix ((shoreFamily M).Tup sort) ((shoreFamily M).Tup sort) ℂ) ⊗ₖ hostMulC M) *
          concatGen sort (M.DR.tensor M.AL) (Y := pair.leftSupport × Fin q)) *
        ((hostCutChartAtC M sort pc)ᴴ ⊗ₖ (hostCutChartAtC M sort pc)ᴴ)) :=
  hostMul_chart_of M sort hpc (M.DR.tensor M.AL) (chartC M) (chartC_hom M) _ _ (capMid_chartC M)
    (hostCutChartAtC_coiso M sort hpc)

include xfer roots conj keep positive d hfinC in
/-- **The fine classes of columns pass the product of the host** (Lemma 15.43(i)). -/
theorem colsPass_hostProduct {pc : (shoreFamily M).Tup sort → ℂ} (hpc : IsPlace M sort pc) :
    HostProduct M sort pc (colsPass M sort pc [true, false]) := by
  have hJ : CommutesPass (mixedListPassColumn M sort (hostZPassR M)) (colsPass M sort pc [true, false])
      (hostCutChartAtC M sort pc) := colsPass_host M xfer roots conj keep positive d hfinC sort hpc
  have hc := (colsPass_onRange M xfer roots conj keep positive d hfinC sort hpc [true, false]).1
  have hc' : mixedListPassColumn M sort (hostZPassR M) * (mixedListPassColumn M sort (hostZPassR M))ᴴ = 1 := by
    obtain ⟨u1, u2⟩ := framePassage_unitary (shoreFamily M) sort M.DR
    obtain ⟨z1, z2⟩ := hostZPass_unitaryC M
    exact (successiveCarrierPassage_unitary _ _ (by rw [conjTranspose_conjTranspose]; exact u1)
      (by rw [conjTranspose_conjTranspose]; exact u2) z1 z2).2
  have hJR : (hostCutChartAtC M sort pc)ᴴ * returning (shoreKindCharts M) sort pc [true, false] =
      (hostCutChartAtC M sort pc)ᴴ := by
    rw [hostCutChartAtC, conjTranspose_mul, returning_herm M hpc, Matrix.mul_assoc, returning_idem' M hpc]
  have hν := (concatGen_commutes sort M.DR (M.DR.tensor M.AL) (hostZPassR M) (hostZPassR_hom M) (hostZPassR M)).passComp
    ((CommutesPass.passOne (cX := listRhoPass (shoreFamily M) sort M.DR)).passKron (sideHostPass_mul M.rightSide))
  exact passesHostMap_of_chart _ _ _ _ hJ hc hc' hJR _ _ _ (hostMul_chartC M sort hpc) hν

end Corner

end ColumnsProduct



end SymPlGH.Paper.Section15Steps
