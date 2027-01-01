module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerMixed
public import SymPlGH.Evaluation.Odd.Structure.ShoreMixedChartR
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chain of the mirror probe of the cell on the host version of the corner of the left probe (Section 15)

Lemma 15.16 (for the mixed pair the realised passage is used).

The mirror of `Record.CellLiftCornerMixed`: the host version of the corner `e calA` of the left probe lies in the host
of the mirror shore, read on `W` along the source identification, on the slice `u ⊗ A_L`, as the fine incidence
`J_L : D_L → A_L`; the mirror four-cycle keeps the range of `1 ⊗ J_L` and restricts there to
`g' = (J_L^* ⊗ 1) S' (1 ⊗ J_L)`:

* `cellMixMatTrue`, `cellMixHomTrue`, `cellMixSlide_true`: the natural map `g'` of `D_R ⊗ D_L` and the slide;
* `cellMixChart_true`, `cellMixHost_true`, `cellMixFactor_true`, `cellMixSquare_true`, `cellMixSquareHost_true`: the
  host version of the left corner in the host of the mirror shore and its mixed host square;
* `cellMixCable_true`: **the cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on the corner
  `e calD` of its probe and on the host version of the corner `e calA` of the left probe, is the cut of the opening of
  `g'`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)

variable (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.ePos RNatCell.Notation.hostL RNatCell.Notation.iL_iR_etc


set_option hygiene false in
local notation "cDR" => (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.leftSupport.card)))⁻¹

open scoped RNatCell.Notation.jA_jD RNatCell.Notation.hostRR RNatCell.Notation.SR_QR_etc

/-- **The double fine compression of the mirror four-cycle** `g' = (J_L^* ⊗ 1) S' (1 ⊗ J_L) : D_R ⊗ D_L → D_L ⊗ D_R`. -/
abbrev cellMixMatTrue : Matrix (pair.rightSupport × pair.leftSupport) (pair.leftSupport × pair.rightSupport) ℂ :=
  ((fineIncidence S.charts.right)ᴴ ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
    (transitS S.charts.left S.charts.leftForm M.hadamard.transpose *
      ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ fineIncidence S.charts.right))

/-- `g'` is natural for both outer codes. -/
abbrev cellMixHomTrue : Carrier.Hom (M.DR.tensor M.DL) (M.DL.tensor M.DR) (cellMixMatTrue M) :=
  (((Carrier.Hom.id M.DR).kron M.fine_hom).comp M.fourCycleR_hom).comp (M.fine_hom.adjoint.kron (Carrier.Hom.id M.DR))

/-- **The mirror four-cycle keeps the range of `1 ⊗ θ'`**, `θ' = c_D⁻¹ J_L`, and restricts there to `g'`. -/
theorem cellMixSlide_true :
    transitS S.charts.left S.charts.leftForm M.hadamard.transpose *
        ((1 : Matrix pair.leftSupport pair.leftSupport ℂ) ⊗ₖ ((cDR) • fineIncidence S.charts.right)) =
      (((cDR) • fineIncidence S.charts.right) ⊗ₖ (1 : Matrix pair.leftSupport pair.leftSupport ℂ)) *
        cellMixMatTrue M := by
  have hsl := transitS_slide S.charts.right S.charts.rightForm S.charts.left S.charts.leftForm M.hadamard
  have iC : (fineIncidence S.charts.right)ᴴ * fineIncidence S.charts.right = 1 := fineIncidence_isometry _
  have hg : cellMixMatTrue M = (secondProbeExchange (doubleFineFourCycle S.charts.right S.charts.left)).map star := by
    rw [cellMixMatTrue, hsl, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, iC, Matrix.one_mul,
      Matrix.one_kronecker_one, Matrix.one_mul]
  rw [hg, Matrix.kronecker_smul, Matrix.mul_smul, hsl, Matrix.smul_kronecker, Matrix.smul_mul]

/-- **The opening of `g'`** as a passage of `F(D_R) ⊗ F(D_L)`. -/
abbrev cellMixTOTrue :
    FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL ⟶ FO O.res hV hp M.DL pDL ⊗ FO O.res hV hp M.DR pDR :=
  tensorOpened O.res hV hp (cellMixHomTrue M) pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL) pDL pDR
    (passesCarrier_tensor O.res hV hp _ _ pDL pDR)

/-- **The host version of the corner `e calA` in the host of the mirror shore**: `q^(-1/2) j_(e calA) F(c_D⁻¹ J_L)`. -/
abbrev cellMixThetaTrue :
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶ FO O.res hV hp M.AL pAL :=
  hadamardClassScale (Fin q) • ((jA) ≫ carrierHom O.res hV hp (M.fine_hom.smul (cDR)) pDL pAL)

/-- The restriction of the mirror four-cycle to the host version of the left corner. -/
abbrev cellMixGpTrue :
    FO O.res hV hp M.DR pDR ⊗ (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⊗ FO O.res hV hp M.DR pDR :=
  (_ ◁ (jA)) ≫ cellMixTOTrue M O hV hp pDL pDR ≫ (BimCat.adj (jA) ▷ _)

/-- **The cut of the opening of `g'` by the corners** `e calD`, `e calA`. -/
abbrev cellMixNuTrue :
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⊗
        (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E :=
  ((j_d) ⊗ₘ (jA)) ≫ cellMixTOTrue M O hV hp pDL pDR ≫ (BimCat.adj (jA) ⊗ₘ BimCat.adj (j_d))

/-- **The mirror four-cycle carries the host version of the left corner to its restriction.** -/
theorem cellMixSquare_true :
    (FO O.res hV hp M.DR pDR ◁ cellMixThetaTrue M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz) ≫
        (shostS M.rightSide.s_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL)).map =
      cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz ≫
        (cellMixThetaTrue M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ▷ FO O.res hV hp M.DR pDR) := by
  have hsl := tensorOpened_slide (R := O.res) (hV := hV) (hp := hp) M.fourCycleR_hom (M.fine_hom.smul (cDR))
    (cellMixHomTrue M) (cellMixSlide_true M) pDR pAL pDL (passesCarrier_tensor O.res hV hp _ _ pDR pAL)
    (passesCarrier_tensor O.res hV hp _ _ pAL pDR) (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (passesCarrier_tensor O.res hV hp _ _ pDL pDR)
  have hk : (_ ◁ (jA)) ≫ cellMixTOTrue M O hV hp pDL pDR ≫ ((BimCat.adj (jA) ≫ (jA)) ▷ _) =
      (_ ◁ (jA)) ≫ cellMixTOTrue M O hV hp pDL pDR :=
    corner_keep_one (d := BimCat.bimMonoidalDagger) (cellPosComm_DR M O hV hp pDR l₀ r₀) (jA)
      (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellMixTOTrue M O hV hp pDL pDR)
  have hS : (shostS M.rightSide.s_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL)).map =
      tensorOpened O.res hV hp M.fourCycleR_hom pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL) pAL pDR
        (passesCarrier_tensor O.res hV hp _ _ pAL pDR) := rfl
  have inner : (FO O.res hV hp M.DR pDR ◁ ((jA) ≫ carrierHom O.res hV hp (M.fine_hom.smul (cDR)) pDL pAL)) ≫
        (shostS M.rightSide.s_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL)).map =
      ((_ ◁ (jA)) ≫ cellMixTOTrue M O hV hp pDL pDR ≫ (BimCat.adj (jA) ▷ _)) ≫
        (((jA) ≫ carrierHom O.res hV hp (M.fine_hom.smul (cDR)) pDL pAL) ▷ FO O.res hV hp M.DR pDR) := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hS, hsl]
    simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc (BimCat.adj (jA)), reassoc_of% hk]
  exact smul_square (hadamardClassScale (Fin q)) _ _ _ inner

/-- The host version of the left corner on the unit slice of the host of the left shore. -/
abbrev cellMixXTrue : (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E ⟶
    (carrierData O.res (M.DL.tensor M.AR) hV hp (passesCarrier_tensor O.res hV hp _ _ pDL pAR)).letter :=
  hadamardClassScale (Fin q) • ((jA) ≫ (ρ_ _).inv ≫ (_ ◁ M.leftSide.unitAR O hV hp pAR) ≫
    M.leftSide.hostZeta O hV hp pDL pAR)

/-- **The host version of the left corner is its chart in the host of the left shore**, in `W Wᵛ`. -/
theorem cellMixChart_true :
    cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
        cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ =
      cellMixXTrue M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz ≫
        BimCat.adj (M.leftSide.shoreHostMap O hV hp (iL) pDL pAR pL1 pLv) ≫ ((ιL) ⊗ₘ BimCat.conjHom (ιL)) := by
  have h := M.leftSide.incD_actChart O hV hp (iL) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true r₀)
    (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
  unfold cellHostChart_false
  rw [← Category.assoc]
  erw [h]
  exact smul_comp_tail _ _ _ _ _ _ _

/-- The source identification as a natural map. -/
abbrev cellSrcHom : Carrier.Hom M.R1 M.L1 (hadamardClassScale (Fin q) • core D.presentation) :=
  M.srcR1_hom.smul (hadamardClassScale (Fin q))

/-- The conjugate of the inverse source identification on the duals. -/
theorem cellSrcInvConj_hom :
    Carrier.Hom M.Lv M.Rv ((hadamardClassScale (Fin q) • core D.presentation)ᴴ.map star) := by
  have e : (hadamardClassScale (Fin q) • core D.presentation)ᴴ.map star =
      hadamardClassScale (Fin q) • ((core D.presentation).map star)ᴴ := by
    ext a b
    simp only [Matrix.map_apply, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      hadamardClassScale_adjoint]
  rw [e]
  exact M.srcRv_hom.adjoint.smul _

/-- **The chart transport of the left corner into the host of the mirror shore** (Lemma 15.16). -/
theorem cellMixMat_transport_true :
    (M.rightSide.gᴴ * (((hadamardClassScale (Fin q) • core D.presentation)ᴴ ⊗ₖ
        (hadamardClassScale (Fin q) • core D.presentation)ᴴ.map star) * M.leftSide.g)) *
        (((1 : Matrix pair.rightSupport pair.rightSupport ℂ) ⊗ₖ onesCol (Fin q)) *
          (Carrier.rightUnitorMat pair.rightSupport)ᴴ) =
      ((onesCol pair.leftSupport ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) * (Carrier.leftUnitorMat (Fin q))ᴴ) *
        ((cDR) • fineIncidence S.charts.right) := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.leftSupport.card)) := M.rightSide.classes
  have hτ : core D.presentation * (core D.presentation)ᴴ = (Fintype.card (Fin q) : ℂ) • 1 :=
    M.hadamard.mul_conjTranspose
  have hq : (Fintype.card (Fin q) : ℂ) ≠ 0 := by rw [Fintype.card_fin]; exact M.card_ne_zero'
  have h := chartL_transport (core D.presentation)ᴴ (core D.presentation) (fineIncidence S.charts.left)
    (fineIncidence S.charts.right) _ (hadamardClassScale_ne_zero' _) hτ (fineIncidence_rowSum S.charts.left)
    M.chartR_iso hq
  rw [conjTranspose_smul, hadamardClassScale_adjoint]
  exact h

set_option hygiene false in
local notation "jBR" => (cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
  cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ≫
  (BimCat.adj ((ιR) ≫ (swR)) ⊗ₘ BimCat.adj (BimCat.conjHom ((ιR) ≫ (swR))))

/-- **The host version of the left corner lies on the slice `u ⊗ A_L` of the host of the mirror shore, as `θ'`.** -/
theorem cellMixHost_true :
    (jBR) ≫ M.rightSide.shoreHostMap O hV hp (iR) pDR pAL pR1 pRv =
      cellMixThetaTrue M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫ (λ_ _).inv ≫
        (openedUnitOf (passesCarrier_unitC O.res hV hp) M.rightSide.D
          (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit) pDR ▷ _) ≫ M.rightSide.hostZeta O hV hp pDR pAL := by
  have hpσ : M.rightSide.posUnit O hV (iR) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀)
  have hpτ : M.leftSide.posUnit O hV (iL) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀)
  rw [cellMixChart_true]
  exact ShoreSide.mixed_chart_host_pad M.rightSide M.leftSide O hV hp (iR) (iL) pDR pAL pR1 pRv pDL pAR pL1 pLv
    (cellSrcHom M) (cellSrcInvConj_hom M) (jA) (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
    (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellPosComm_DL M O hV hp pDL l₀ r₀) hpσ hpτ
    M.srcScale_coiso M.srcScale_iso (M.fine_hom.smul (cDR)) (cellMixMat_transport_true M) (hadamardClassScale (Fin q))

include pDR pRv in
/-- **The host version of the left corner lies in the range of the pad of the mirror shore on `W`.** -/
theorem cellMixFactor_true :
    (jBR) ≫ (((ιR) ≫ (swR)) ⊗ₘ BimCat.conjHom ((ιR) ≫ (swR))) =
      cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
        cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ := by
  have hpσ : M.rightSide.posUnit O hV (iR) ≫ (ePos) = ePos :=
    M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀)
  rw [cellMixChart_true]
  exact ShoreSide.mixed_chart_factor_pad M.rightSide M.leftSide O hV hp (iR) (iL) pR1 pDL pAR pL1 pLv
    (cellSrcHom M) (cellSrcInvConj_hom M) (jA) (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
    (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellPosComm_DL M O hV hp pDL l₀ r₀) hpσ
    M.srcScale_coiso (hadamardClassScale (Fin q))

/-- **The mixed host square of the mirror shore at the cell** (Lemma 15.16). -/
theorem cellMixSquareHost_true :
    (((SDT).X.DF.obj ◁ (jBR)) ≫ BimCat.adj (SDT).X.c.map) =
      (((SR).H.k ▷ _) ≫ cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz ≫
        (_ ◁ BimCat.adj (SR).H.k)) ≫ ((jBR) ▷ (SDT).X.DF.obj) :=
  ShoreHost.host_mixed_corner (hostRR)
    (shostR M.rightSide.r_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL))
    (shostS M.rightSide.s_hom M.rightSide.laws (M.rightSide.hostPasses O hV hp pDR pAL))
    (carrierTensorIso O.res M.rightSide.D M.rightSide.A hV hp pDR pAL (passesCarrier_tensor O.res hV hp _ _ pDR pAL))
    rfl rfl (openedUnitOf (passesCarrier_unitC O.res hV hp) M.rightSide.D
      (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit) pDR)
    (tensorOpened_throughUnit (R := O.res) (hV := hV) (hp := hp) (passesCarrier_unitC O.res hV hp)
      (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit) M.rightSide.r_hom pDR pDR
      (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (passesCarrier_tensor O.res hV hp _ _ pDR pDR)
      (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_unitC O.res hV hp) pDR)
      (passesCarrier_tensor O.res hV hp _ _ pDR (passesCarrier_unitC O.res hV hp)) M.rightSide.laws.r_unitThrough)
    (jBR) (cellMixThetaTrue M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz)
    (cellMixHost_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz)
    (cellMixSquare_true M O hV hp pDL pAR pL1 pLv pAL pDR l₀ r₀ hVe hpe hVz)

/-- **The cable of the chain of the mirror shore and its mate through `W Wᵛ`, read on the corner `e calD` of its probe
and on the host version of the corner `e calA` of the left probe, is the cut of the opening of `g'`** (Lemma 15.16). -/
theorem cellMixCable_true :
    (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
        (cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
          cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)) ≫
        ((SDT).chainPassage.cable (SDT).matePassage).map =
      cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        ((cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz ≫
          cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ⊗ₘ
          cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) := by
  have hge : ((j_d) ▷ _) ≫ cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz ≫
      (_ ◁ unitLeft (ePos) (FO O.res hV hp M.DR pDR)) =
      ((j_d) ▷ _) ≫ cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz :=
    keep_two_whisker (d := BimCat.bimMonoidalDagger) (cellPos_idem' M O hV l₀ r₀)
      (cellPosComm_DR M O hV hp pDR l₀ r₀) (cellPosComm_DL M O hV hp pDL l₀ r₀) (j_d) (jA)
      (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellMixTOTrue M O hV hp pDL pDR)
  have key := BimCat.shoreDataT_mixed_corner (SR) (QR) (M.toPair.srcWire O hV hp pR1 pL1)
    (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed
    (jBR) (cellMixGpTrue M O hV hp pDL pAR pL1 pLv pDR l₀ r₀ hVe hpe hVz)
    (cellMixSquareHost_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (M.cellSplitDRight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀)) (cellPos_idem' M O hV l₀ r₀) hge
  have e := cellMixFactor_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz
  exact (congrArg (fun t => (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ t) ≫
      ((SDT).chainPassage.cable (SDT).matePassage).map) e.symm).trans
    (key.trans ((congrArg (· ≫ _) (whisker_sandwich (d := BimCat.bimMonoidalDagger) (j_d) (jA)
      (cellMixTOTrue M O hV hp pDL pDR))).trans
      (congrArg (fun t => cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (t ⊗ₘ cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)) e)))

end SymPlGH.Evaluation.Odd.Record
