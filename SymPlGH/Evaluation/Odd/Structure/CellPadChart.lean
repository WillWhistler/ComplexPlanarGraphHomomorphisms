module

public import SymPlGH.Evaluation.Odd.Structure.MirrorChartMul
public import SymPlGH.Evaluation.Odd.Fine.HostInclOpen
public import SymPlGH.Evaluation.Odd.Chains.CellPairChart
public import SymPlGH.Evaluation.Odd.Structure.CellCornerSplits
public import SymPlGH.Evaluation.Odd.Structure.ShoreMirrorSource
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwist
public import SymPlGH.Evaluation.Odd.Fine.CornerCutSquare

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the fine host on the double cut of the pad at a cell (Section 15)

Lemmas 15.16 and 15.17 (`G` is an algebra isomorphism from the fine host `C := D_R ⊗ D_L`, with the product
`(μ_(D_R) ⊗ μ_(D_L))(I ⊗ τ ⊗ I)` and the unit `η ⊗ η`, onto `Z`, with `G(e_μ ⊗ e_λ) := m^(1/2) Q'_μ P_λ`;
`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e` is the fine host `C_0`; the S-host of the mirror shore,
`G_R'(e_μ ⊗ e_x) := b^(1/2) Q'_μ P_x`, and the source identification of the mirror wire with the wire; the pad
`S = eF_A(V)` of the matching cut).

At the matrices `M` of a support pair on a joint old opening and a cell `c = (l, r)`, with the opened fine host
`H = F(D_R) ⊗ F(D_L)`:

* `cellFineMul`, `cellFineUnit`: the opened product of the fine host through the mixed exchange `τ` of the family, and
  its opened unit;
* `cellFineIncl`: **the fine host in the mirror S-host**, the opening of `1 ⊗ J_L : D_R ⊗ D_L → D_R ⊗ A_L`, isometric
  and carrying the product and unit of the fine host to `h_L^(-1/2)` times those of the S-host (`cellFineIncl_mul`,
  `cellFineIncl_unit`, `cellFineIncl_iso`; Lemma 15.16: `P_λ = ∑_(x ∈ λ) P_x`);
* `cellPadChart`: **the chart of the fine host on the double cut `S Sᵛ` of the pad of the cell**: the inclusion, the
  host chart of the mirror shore, the source identification `W' ≅ W` and the cut by the position of the cell; it carries
  the product and the unit of the fine host to those of `S.dualEnd (h_L^(-1/2) b^(1/2))` (`cellPadChart_mul`,
  `cellPadChart_unit`) and has initial projection the action of the position of the cell (`cellPadChart_iso`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

/-- The class incidence carries the column of ones to `α` times the column of ones. -/
theorem fineIncidence_mul_onesCol {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
    (C : MaskedHadamardClassNumbering H S) :
    fineIncidence C * onesCol S = hadamardClassScale (Fin (Fintype.card I / S.card)) • onesCol I := by
  ext x ⟨⟩
  simp only [Matrix.mul_apply, fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply, Equiv.refl_apply,
    onesCol, Matrix.smul_apply, smul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)

/-- The product of the fine host `D_R ⊗ D_L` through the mixed exchange, natural for the outer codes. -/
theorem fineHostMul_hom : Carrier.Hom ((M.DR.tensor M.DL).tensor (M.DR.tensor M.DL)) (M.DR.tensor M.DL)
    (openedMul (coordinateCopy (C := pair.leftSupport))ᴴ (M.family.exchange false true).exchange
      (coordinateCopy (C := pair.rightSupport))ᴴ) :=
  Carrier.hom_openedMul (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic)
    (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) M.mixed_hom

/-- The unit of the fine host, natural for the outer codes. -/
theorem fineHostUnit_hom :
    Carrier.Hom (Carrier.unitC _) (M.DR.tensor M.DL) (onesCol (pair.leftSupport × pair.rightSupport)) :=
  hom_onesCol (M.DR.tensor M.DL) (Carrier.carrierRowUnit_tensor M.DR M.DL M.DR_rowUnit M.DL_rowUnit)

/-- The inclusion `1 ⊗ J_L : D_R ⊗ D_L → D_R ⊗ A_L`, natural for the outer codes. -/
theorem fineIncl_hom : Carrier.Hom (M.DR.tensor M.DL) (M.DR.tensor M.AL)
    ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) :=
  (Carrier.Hom.id M.DR).kron M.fine_hom


section Cell

variable (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

/-- The packages of the mirror shore at the left slot of the cell. -/
abbrev cellSRp :=
  M.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv pAR (M.outerFamily.sort_slotAt false c.1)

/-- **The fine host in the mirror S-host**: the opening of `1 ⊗ J_L`. -/
abbrev cellFineIncl :
    FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL ⟶
      FO O.res hV hp (M.DR.tensor M.AL) (passesCarrier_tensor O.res hV hp _ _ pDR pAL) :=
  inclOpen O.res hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDR pAL) M.fineIncl_hom

/-- **The opened product of the fine host** `(Φ ⊗ Φ) Φ₂ F(μ₀) Φ⁻¹`, `μ₀` the product through the mixed exchange. -/
abbrev cellFineMul :
    (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL) ⊗ (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL) ⟶
      FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL :=
  ((carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)).hom ⊗ₘ
      (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)).hom) ≫
    (carrierTensorIso O.res (M.DR.tensor M.DL) (M.DR.tensor M.DL) hV hp
      (passesCarrier_tensor O.res hV hp _ _ pDR pDL) (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
        (passesCarrier_tensor O.res hV hp _ _ pDR pDL))).hom ≫
    carrierHom O.res hV hp M.fineHostMul_hom
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
        (passesCarrier_tensor O.res hV hp _ _ pDR pDL)) (passesCarrier_tensor O.res hV hp _ _ pDR pDL) ≫
    (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)).inv

/-- **The opened unit of the fine host**. -/
abbrev cellFineUnit : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL :=
  (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
    carrierHom O.res hV hp M.fineHostUnit_hom (passesCarrier_unitC O.res hV hp)
      (passesCarrier_tensor O.res hV hp _ _ pDR pDL) ≫
    (carrierTensorIso O.res M.DR M.DL hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)).inv

/-- **The fine host in the mirror S-host carries the product** to `h_L^(-1/2)` times the product of the S-host. -/
theorem cellFineIncl_mul :
    (M.cellFineIncl O hV hp pDL pDR pAL ⊗ₘ M.cellFineIncl O hV hp pDL pDR pAL) ≫
        (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).H.Z.mul =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (M.cellFineMul O hV hp pDL pDR ≫ M.cellFineIncl O hV hp pDL pDR pAL) := by
  have h := inclOpen_mul O.res hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDR pAL) M.fineIncl_hom M.fineHostMul_hom M.hostMulR_hom
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
      (passesCarrier_tensor O.res hV hp _ _ pDR pDL))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
      (passesCarrier_tensor O.res hV hp _ _ pDR pAL)) _ M.mirrorHost_incl
  have hZ : (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).H.Z.mul =
      (carrierTensorIso O.res (M.DR.tensor M.AL) (M.DR.tensor M.AL) hV hp
        (passesCarrier_tensor O.res hV hp _ _ pDR pAL) (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
          (passesCarrier_tensor O.res hV hp _ _ pDR pAL))).hom ≫
      carrierHom O.res hV hp M.hostMulR_hom
        (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
          (passesCarrier_tensor O.res hV hp _ _ pDR pAL)) (passesCarrier_tensor O.res hV hp _ _ pDR pAL) :=
    letterMul_eq O.res (M.DR.tensor M.AL) _ hV hp M.hostMulR_hom _ _ _
  rw [hZ]
  exact h

/-- `1 ⊗ J_L` carries the column of ones to `h_L^(-1/2)` times the column of ones. -/
theorem fineIncl_mul_onesCol :
    ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) *
        onesCol (pair.leftSupport × pair.rightSupport) =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        onesCol (pair.leftSupport × Fin q) := by
  ext ⟨t, x⟩ ⟨⟩
  have h := congrFun (congrFun (fineIncidence_mul_onesCol charts.right) x) ()
  simp only [Matrix.mul_apply, Matrix.smul_apply, onesCol, of_apply, smul_eq_mul, mul_one] at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [kroneckerMap_apply, Matrix.one_apply, onesCol, of_apply, mul_one, ite_mul, one_mul, zero_mul,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single t (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hb]) (by simp)]
  simpa using h

/-- `1 ⊗ J_L` is an isometry. -/
theorem fineIncl_isometry :
    ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right)ᴴ *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence charts.right) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, fineIncidence_isometry,
    one_kronecker_one]

/-- **The fine host in the mirror S-host carries the unit** to `h_L^(-1/2)` times the unit of the S-host. -/
theorem cellFineIncl_unit :
    M.cellFineUnit O hV hp pDL pDR ≫ M.cellFineIncl O hV hp pDL pDR pAL =
      hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) •
        (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).H.Z.unit := by
  have h := inclOpen_unit O.res hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDR pAL) M.fineIncl_hom M.fineHostUnit_hom
    (hom_onesCol (M.DR.tensor M.AL) M.hostR_rowUnit) (passesCarrier_unitC O.res hV hp) _ fineIncl_mul_onesCol
  have hZ : (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).H.Z.unit =
      (unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
        carrierHom O.res hV hp (hom_onesCol (M.DR.tensor M.AL) M.hostR_rowUnit) (passesCarrier_unitC O.res hV hp)
          (passesCarrier_tensor O.res hV hp _ _ pDR pAL) :=
    letterUnit_eq O.res (M.DR.tensor M.AL) _ hV hp M.hostMulR_hom _ _ _
  rw [hZ]
  exact h

/-- The fine host is isometrically included in the mirror S-host. -/
theorem cellFineIncl_iso :
    M.cellFineIncl O hV hp pDL pDR pAL ≫ Chains.BimCat.adj (M.cellFineIncl O hV hp pDL pDR pAL) = 𝟙 _ :=
  inclOpen_iso O.res hV hp pDR pDL _ _ M.fineIncl_hom fineIncl_isometry

variable (pLv : CPass O.res V M.Lv)

include pAL pR1 pRv pAR pL1 pLv in
/-- **The position of the cell acts equally on both sides of the opened fine host** `F(D_R) ⊗ F(D_L)`. -/
theorem cellFine_commutes :
    UnitCommutes (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
      (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL) := by
  have hR := M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv c
  have hL := M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv c
  rw [M.leftPosS_comp_rightPosS O hV c] at hR hL
  exact Fine.unitCommutes_tensor hR hL

/-- The position of the mirror shore at the left slot of the cell contains the position of the cell. -/
theorem cellPos_le_mirror :
    Chains.BimCat.centralUnit (F := cornerRefFrobenius hV)
        (M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false c.1)) (M.rightSide.pos_central O hV _) ≫
      Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c) =
    Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c) := by
  rw [Chains.BimCat.centralUnit_comp]
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_centralUnit, Chains.BimCat.mat_centralUnit]
  congr 1
  change (_ * M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false c.1)) *
      M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false c.1) = _
  rw [mul_assoc, M.rightSide.pos_idem O hV _]

/-- **The chart of the fine host on the double cut of the pad of the cell** (for Lemma 15.17): the inclusion
into the mirror S-host, its host chart, the source identification and the cut by the position of the cell. -/
abbrev cellPadChart :=
  (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).padChart (M.srcWire O hV hp pR1 pL1) (M.cellPos O hV c)
    (M.cellPos_central O hV c) (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c) (M.cellFineIncl O hV hp pDL pDR pAL)

include pLv in
/-- **The chart of the fine host on the pad carries the product** of the fine host to the product of
`S.dualEnd (h_L^(-1/2) b^(1/2))`, `S` the pad of the cell. -/
theorem cellPadChart_mul :
    (M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c ⊗ₘ M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c) ≫
        (Chains.BimCat.cutEnd (M.cellPos O hV c) (M.cellPos_central O hV c) (carrierData O.res M.L1 hV hp pL1).letter
          (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
            chartUnitScale (Fin q) pair.leftSupport)).mul =
      M.cellFineMul O hV hp pDL pDR ≫ M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c :=
  (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).padChart_mul (M.srcWire O hV hp pR1 pL1) (M.srcWire_iso O hV hp pR1 pL1)
    (M.cellPos O hV c) (M.cellPos_central O hV c) (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)
    (M.cellFineIncl O hV hp pDL pDR pAL)
    (by
      have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
      exact hadamardClassScale_ne_zero' _)
    (M.cellFine_commutes O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv)
    (M.cellFineIncl_mul O hV hp pDL pDR pAL pR1 pRv pAR c)

/-- **The chart of the fine host on the pad carries the unit** of the fine host to the unit of
`S.dualEnd (h_L^(-1/2) b^(1/2))`. -/
theorem cellPadChart_unit :
    M.cellFineUnit O hV hp pDL pDR ≫ M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c =
      (Chains.BimCat.cutEnd (M.cellPos O hV c) (M.cellPos_central O hV c) (carrierData O.res M.L1 hV hp pL1).letter
        (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)
        (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
          chartUnitScale (Fin q) pair.leftSupport)).unit :=
  (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).padChart_unit (M.srcWire O hV hp pR1 pL1) (M.srcWire_iso O hV hp pR1 pL1)
    (M.srcWire_coiso O hV hp pR1 pL1) (M.cellPos O hV c) (M.cellPos_central O hV c) (M.cellPos_mul_self O hV c)
    (M.cellPos_star O hV c) (M.cellFineIncl O hV hp pDL pDR pAL)
    (M.cellFineIncl_unit O hV hp pDL pDR pAL pR1 pRv pAR c) (M.cellPos_le_mirror O hV c)

include pLv in
/-- **The chart of the fine host on the pad is a partial isometry** with initial projection the action of the
position of the cell. -/
theorem cellPadChart_iso :
    M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c ≫
        Chains.BimCat.adj (M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c) =
      unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
        (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL) :=
  (M.cellSRp O hV hp pDR pAL pR1 pRv pAR c).padChart_iso (M.srcWire O hV hp pR1 pL1) (M.srcWire_iso O hV hp pR1 pL1)
    (M.cellPos O hV c) (M.cellPos_central O hV c) (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)
    (M.cellFineIncl O hV hp pDL pDR pAL) (M.cellFine_commutes O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv)
    (M.cellFineIncl_iso O hV hp pDL pDR pAL) (M.cellPos_le_mirror O hV c)

end Cell

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
