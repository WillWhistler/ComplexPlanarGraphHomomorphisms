module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartIso
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerVacuum
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumCup
public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistVacuum
public import SymPlGH.Decision.Spaces.Pair.ChartCupCharts
public import SymPlGH.Evaluation.Odd.Fine.LabelOpening
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The range of the chart of the twisted vacuum of the cell is invariant for the cup of the wire algebra
# (Lemma 15.17)

Lemma 15.17 (the range is adjoint-closed), Lemma 15.17,
Section 15 (`C := S Sᵛ = e F_A(V) F_A(V)ᵛ e`), Section 15 (the fine host
`D_R ⊗ D_L` with the product `(μ ⊗ μ)(I ⊗ τ ⊗ I)` and the unit `η ⊗ η`).

* `cellFineUnit_eq_opened`: the unit of the fine host is the tensor of the opened units of `F(D_R)` and `F(D_L)`;
* `cellFine_cupInvariant`: **the tensor of the opened vacua `F(P₀^R) ⊗ F(P₀^L)` is invariant for the cup of the fine
  host**: each opened vacuum is invariant for its COPY cup and passes the opened mixed exchange in its slot;
* `cellVacE_hom_true`, `cellVacE_hom_false`: the vacua on the words with the projection letters read as the vacua of
  the descended probes;
* `RNatCell.cellVacChart_cupInvariant`: **the range `ψ^* ψ` of the chart `ψ` of the twisted vacuum of the cell into
  `W Wᵛ` is invariant for the cup of `W.dualEnd s`** (the premise `hcup` of `elementActR_star_of_chartCut`): the range
  of the inclusion of the pad is a two-sided cut (`cupInvariant_lact_ract`), the chart of the fine host on the pad
  carries the cups and has initial projection the position of the cell, and the vacuum letters read on the fine host
  are `F(P₀^R) ⊗ F(P₀^L)` cut by the position (`cellIncB_probeVac`, `cellIncA_probeVac`); the chart of the fine host
  is onto the pad (`cellPadChart_range`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section FineHost

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))

/-- **The unit of the fine host is the tensor of the opened units of `F(D_R)` and `F(D_L)`.** -/
theorem cellFineUnit_eq_opened :
    (λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
        (((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit) (passesCarrier_unitC O.res hV hp)
            pDR) ⊗ₘ
        ((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit) (passesCarrier_unitC O.res hV hp)
            pDL)) =
      M.cellFineUnit O hV hp pDL pDR := by
  have π : SHostPasses O.res (V := V) M.DR M.DL := by
    constructor <;> repeat' first | exact pDR | exact pDL | exact passesCarrier_unitC O.res hV hp |
      apply passesCarrier_tensor O.res hV hp
  have h := hostUnitOf_eq_hostUnit O.res hV hp (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit)
    (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit) M.fineHostUnit_hom π onesCol_prod_eq_chain
  rw [MonoidalCategory.tensorHom_def]
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- **The opened vacua of the two fine strands are invariant for the cup of the fine host** (Lemma 15.17): the cup of
the twisted product is `(c_R ⊗ c_L)(I ⊗ F(τ)^* ⊗ I)`, each opened vacuum is invariant for its COPY cup
(`ShoreSide.vacOpen_cupInvariant`) and passes the opened mixed exchange in its slot. -/
theorem cellFine_cupInvariant :
    CupInvariant (M.cellFineUnit O hV hp pDL pDR ≫
        (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.cellFineMul O hV hp pDL pDR))
      (M.rightSide.vacOpen (M.rightVacuum d) O hV hp pDR ⊗ₘ M.leftSide.vacOpen (M.leftVacuum d) O hV hp pDL) := by
  have hR := M.rightSide.vacOpen_cupInvariant (M.rightVacuum d) O hV hp pDR
  have hL := M.leftSide.vacOpen_cupInvariant (M.leftVacuum d) O hV hp pDL
  have hT := cupInvariant_twistedCup (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (M.shoreTwist O hV hp pDL pDR) hR hL (M.rightSide.vacOpen_adjoint (M.rightVacuum d) O hV hp pDR)
    (M.leftSide.vacOpen_adjoint (M.leftVacuum d) O hV hp pDL)
    (M.shoreTwist_vacLeft d O hV hp pDL pDR (M.leftVacuum d) rfl)
    (M.shoreTwist_vacRight d O hV hp pDL pDR (M.rightVacuum d) rfl)
  have hu := cellFineUnit_eq_opened M O hV hp pDL pDR
  have hm := cellFineMul_eq_twist M O hV hp pDL pDR
  have e : M.cellFineUnit O hV hp pDL pDR ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.cellFineMul O hV hp pDL pDR) =
      ((λ_ (𝟙_ (BimCat (cornerRefFrobenius hV)))).inv ≫
        ((((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol M.rightSide.D M.rightSide.D_rowUnit) (passesCarrier_unitC O.res hV hp)
            pDR) ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
              (openedCarrierProd M.rightSide.D (Carrier.hom_copy_of_carrierMagic M.rightSide.D M.rightSide.D_magic)
                pDR (passesCarrier_tensor O.res hV hp M.rightSide.D M.rightSide.D pDR pDR))) ⊗ₘ
        (((unitCarrierIso O.res hV hp (passesCarrier_unitC O.res hV hp)).hom ≫
          carrierHom O.res hV hp (hom_onesCol M.leftSide.D M.leftSide.D_rowUnit) (passesCarrier_unitC O.res hV hp)
            pDL) ≫ (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
              (openedCarrierProd M.leftSide.D (Carrier.hom_copy_of_carrierMagic M.leftSide.D M.leftSide.D_magic)
                pDL (passesCarrier_tensor O.res hV hp M.leftSide.D M.leftSide.D pDL pDL))))) ≫
        twist (FO O.res hV hp M.DR pDR) (FO O.res hV hp M.DL pDL)
          ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (M.shoreTwist O hV hp pDL pDR)) := by
    rw [← hu, hm, (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint_comp, twist_adjoint,
      adjoint_tensorHom']
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  rw [e]
  exact hT

end FineHost

section Vacua

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- The vacuum of the mirror probe on the words with the projection letters reads as the vacuum of the descended
probe. -/
theorem cellVacE_hom_true :
    (cellVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true).hom =
      M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false l₀) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The vacuum of the left probe on the words with the projection letters reads as the vacuum of the descended
probe. -/
theorem cellVacE_hom_false :
    (cellVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false).hom =
      M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true r₀) :=
  (Category.id_comp _).trans (Category.comp_id _)

end Vacua

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY Notation.sY Notation.dB Notation.IncCY
  Notation.VacEY_FHY_etc

set_option maxHeartbeats 4000000 in
/-- **The vacuum letters read on the fine host are the opened vacua cut by the position of the cell**:
`K^* (ι^* ι) K = (F(P₀^R) ⊗ F(P₀^L)) e` for `K = (i_B ⊗ i_A)^* (j_R ⊗ j_L)` (Lemma 15.16). -/
theorem cellVacLetters_fine :
    (dB).adjoint (KY) ≫ ((dB).adjoint (VIY).hom ≫ (VIY).hom) ≫ (KY) = ((vRY) ⊗ₘ (vLY)) ≫ unitLeft (posY) (FHY) := by
  have hpos := Y.M.leftPosS_comp_rightPosS Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)
  have he₀ : (e₀Y) ≫ (e₀Y) = (e₀Y) := hpos.symm ▸ Y.posY_idem
  have hrR := Y.M.cellSplitCalARight_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hrL := Y.M.cellSplitCalALeft_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hbR := cellIncB_probeVac Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner
    Y.gradeVe_mem Y.gradeVe_pos (Y.M.rightVacuum Y.d)
  have hbL := cellIncA_probeVac Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner
    Y.gradeVe_mem Y.gradeVe_pos (Y.M.leftVacuum Y.d)
  have vt := cellVacE_hom_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have vf := cellVacE_hom_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have pt := congrArg InducedCategory.Hom.hom (cellLastι_proj Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw true)
  have pf := congrArg InducedCategory.Hom.hom (cellLastι_proj Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw false)
  -- the vacuum letters on the probes
  have hPi : (dB).adjoint (VIY).hom ≫ (VIY).hom = ((VacEY) true).hom ⊗ₘ ((VacEY) false).hom :=
    (congrArg (fun t => t ≫ (VIY).hom) (BimCat.adj_tensorHom_bim ((IncCY) true).hom ((IncCY) false).hom)).trans
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun a b => a ⊗ₘ b) pt pf))
  -- the corners of the vacua
  have hbR' : (JCY).iB ≫ ((VacEY) true).hom ≫ (dB).adjoint (JCY).iB =
      (SplRY).j ≫ (vRY) ≫ (dB).adjoint (SplRY).j := by
    rw [vt]; exact hbR
  have hbL' : (JCY).iA ≫ ((VacEY) false).hom ≫ (dB).adjoint (JCY).iA =
      (SplLY).j ≫ (vLY) ≫ (dB).adjoint (SplLY).j := by
    rw [vf]; exact hbL
  have fR := corner_conj_cut (dB) (JCY).iB (SplRY).j ((VacEY) true).hom (vRY) he₀ hrR hbR'
  have fL := corner_conj_cut (dB) (JCY).iA (SplLY).j ((VacEY) false).hom (vLY) he₀ hrL hbL'
  have hs := conj_tensor_split (dB) (JCY).iB (JCY).iA (SplRY).j (SplLY).j ((VacEY) true).hom ((VacEY) false).hom
  have hcR := Y.M.posCommutes_calA_right Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR)
  have ht := unitLeft_tensorHom_of_commutes (Y := FO Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL
    (cpass_whole Y.O.res Y.M.DL)) he₀ hcR
  have hu : unitLeft (e₀Y) (FHY) = unitLeft (posY) (FHY) := congrArg (fun z => unitLeft z (FHY)) hpos
  exact (congrArg (fun t => (dB).adjoint (KY) ≫ t ≫ (KY)) hPi).trans <| hs.trans
    ((congrArg₂ (fun a b => a ⊗ₘ b) fR fL).trans
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm.trans
      (congrArg (fun t => ((vRY) ⊗ₘ (vLY)) ≫ t) (ht.trans hu))))

open scoped Notation.cupWY_padEY_etc

set_option maxHeartbeats 2000000 in
/-- The inclusion of the pad carries the cup of `W.dualEnd s` to the cup of the pad algebra. -/
theorem cellPad_cup : (cupWY) ≫ ((dB).adjoint (padIncl) ⊗ₘ (dB).adjoint (padIncl)) =
    (padEY).unit ≫ (dB).adjoint (padEY).mul := by
  have hmι := BimCat.pairIncl_mul (padιY)
    (BimCat.cutι_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
      (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
      (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
      (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) (sY)
  have huι := BimCat.cutPairIncl_unit (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (sY)
  exact cup_comp_adjoint_tensor_of_mul (dB) hmι huι

set_option maxHeartbeats 2000000 in
/-- The range of the inclusion of the pad, a two-sided cut, is invariant for the cup of `W.dualEnd s`. -/
theorem cellPad_range_cup : CupInvariant (cupWY) ((dB).adjoint (padIncl) ≫ (padIncl)) := by
  have hrι := BimCat.cutPairIncl_range (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  have h := cupInvariant_lact_ract (Y.posY_idem) (cupWY)
  exact (congrArg (CupInvariant (cupWY)) hrι).mpr h

set_option maxHeartbeats 2000000 in
/-- The chart of the fine host carries the cup of the fine host to the cup of the pad algebra (it is onto the
pad). -/
theorem cellPadChart_cup :
    (cupFY) ≫ ((chiY) ⊗ₘ (chiY)) = (padEY).unit ≫ (dB).adjoint (padEY).mul := by
  have hcm := Y.M.cellPadChart_mul Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hci := Y.M.cellPadChart_iso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hcf := Y.M.cellPadChart_fixed Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hcu := Y.M.cellPadChart_unit Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR)
  have hcomm := Y.M.cellFine_commutes Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hEa : (dB).adjoint (unitLeft (posY) (FHY)) = unitLeft (posY) (FHY) :=
    (unitLeft_adjoint (d := dB) _ _).trans (congrArg (fun z => unitLeft z (FHY))
      (BimCat.adj_centralUnit _ _ (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))))
  have hME := (unitLeft_tensorHom_mul hcomm (unitLeft_idem' Y.posY_idem (FHY))
    (Y.M.cellFineMul Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.DR))).symm
  have hχco := Y.M.cellPadChart_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  exact cup_comp_tensor_of_coiso (dB) hcm hχco hci hcf hEa hME hcu

set_option maxHeartbeats 2000000 in
/-- The initial projection of the chart of the fine host, the position of the cell, is invariant for the cup of the
fine host. -/
theorem cellPadChart_range_cup : CupInvariant (cupFY) ((chiY) ≫ (dB).adjoint (chiY)) := by
  have hci := Y.M.cellPadChart_iso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hcomm := Y.M.cellFine_commutes Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have h := cupInvariant_unitLeft Y.posY_idem hcomm (cupFY)
  exact (congrArg (CupInvariant (cupFY)) hci).mpr h

set_option maxHeartbeats 2000000 in
/-- The vacuum letters read on the fine host are invariant for the cup of the fine host. -/
theorem cellVacLetters_cup : CupInvariant (cupFY) (PFY) := by
  have hcomm := Y.M.cellFine_commutes Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hF := cellFine_cupInvariant Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) Y.d
  have hnat : ((vRY) ⊗ₘ (vLY)) ≫ unitLeft (posY) (FHY) = unitLeft (posY) (FHY) ≫ ((vRY) ⊗ₘ (vLY)) :=
    (unitLeft_natural _ _).symm
  have hP0 := cupInvariant_comp hF (cupInvariant_unitLeft Y.posY_idem hcomm (cupFY)) hnat
  exact (congrArg (CupInvariant (cupFY)) Y.cellVacLetters_fine).mpr
    ((congrArg (CupInvariant (cupFY)) hnat).mpr hP0)

set_option maxHeartbeats 2000000 in
/-- The vacuum letters read on the fine host commute with the initial projection of the chart of the fine host. -/
theorem cellVacLetters_comm : (PFY) ≫ ((chiY) ≫ (dB).adjoint (chiY)) = ((chiY) ≫ (dB).adjoint (chiY)) ≫ (PFY) := by
  have hci : (chiY) ≫ (dB).adjoint (chiY) = unitLeft (posY) (FHY) :=
    Y.M.cellPadChart_iso Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hPF := Y.cellVacLetters_fine
  have hnat : ((vRY) ⊗ₘ (vLY)) ≫ unitLeft (posY) (FHY) = unitLeft (posY) (FHY) ≫ ((vRY) ⊗ₘ (vLY)) :=
    (unitLeft_natural _ _).symm
  exact (congrArg₂ (fun a b => a ≫ b) hPF hci).trans ((congrArg₂ (fun a b => a ≫ b) hci hPF).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ unitLeft (posY) (FHY)) hnat.symm))).symm

set_option maxHeartbeats 2000000 in
/-- **The range of the chart of the twisted vacuum of the cell is invariant for the cup of the wire algebra**
(Lemma 15.17): `c (1 ⊗ ψ^* ψ) = c (ψ^* ψ ⊗ ψ^* ψ)` for the cup `c` of `W.dualEnd s`. -/
theorem cellVacChart_cupInvariant :
    CupInvariant (cupWY) ((dB).adjoint Y.cellVacChart ≫ Y.cellVacChart) := by
  have hι := BimCat.cutPairIncl_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
    (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
    (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
  have L := cupInvariant_chartRange_layers (dB) (VIY).hom (KY) (chiY) (padIncl) hι Y.cellPad_cup
    Y.cellPad_range_cup Y.cellPadChart_cup Y.cellPadChart_range_cup Y.cellVacLetters_cup
    Y.cellVacLetters_comm
  have e : Y.jHostChart ≫ (padIncl) = (KY) ≫ (chiY) ≫ (padIncl) :=
    (Category.assoc _ _ _).trans ((congrArg (fun t => BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) ≫ t)
      (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm)
  have e' : Y.cellVacChart = (VIY).hom ≫ (KY) ≫ (chiY) ≫ (padIncl) := congrArg (fun t => (VIY).hom ≫ t) e
  exact (congrArg (fun ψ => CupInvariant (cupWY) ((dB).adjoint ψ ≫ ψ)) e').mpr L

end RNatCell

end SymPlGH.Evaluation.Odd.Record
