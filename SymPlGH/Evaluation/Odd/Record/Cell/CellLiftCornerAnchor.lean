module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerOwn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftDescent
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftAnchorHost
public import SymPlGH.Evaluation.Odd.Chains.ShoreHostChartUnit
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreHostChartActual
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The realized probes of the cell and their host versions (Lemma 15.16)

Lemma 15.16 (the realization of the descended probe in
`Wᵛ W Wᵛ W` by the left action in the S-host chart).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`:

* `cellGaugePreFalse`, `cellHostChartPreFalse` (with `_actual`): the seed gauge and the host chart of the left probe
  as supported actual maps of the words of the cell;
* `cellHostWFalse`, `cellHostU_false`: the host version of the left probe in `W Wᵛ` and its identification with the
  realized left probe (the adjoint of the realization, the adjoint seed gauge and the host version), with its
  isometry, range, unit and right-action laws;
* `cellLiftLetter_host_false`: **the passage of a lift through the realized left probe, on the seed gauge, is its
  passage through the host version** (Lemma 15.16 at the unit anchor).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.Pre Notation.LIn RNatCell.Notation.JB RNatCell.Notation.ChAct

set_option hygiene false in
local notation "SpL" => M.leftSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
  (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _)

/-- **The seed gauge of the left probe** as a map of the words of the cell. -/
abbrev cellGaugePreFalse :
    @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.D false)) (.letter (.P false)) :=
  InducedCategory.homMk (SpL).seedData.gauge

/-- **The host chart of the left probe** as a map of the words of the cell, into `W Wᵛ`. -/
abbrev cellHostChartPreFalse :
    @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.D false)) (.tensor (.letter .W) (.letter .Wd)) :=
  InducedCategory.homMk (cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)

/-- The seed gauge of the left probe is a supported actual map (Lemma 15.16). -/
theorem cellGaugePre_actual_false :
    cellGaugePreFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    (cellRangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The host chart of the left probe is a supported actual map** (Lemma 15.16: the left action in the S-host
chart and the pad of the shore). -/
theorem cellHostChartPre_actual_false :
    cellHostChartPreFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    (((LIn).hostChart_actual (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _) (RangeActual.id _)
      ((LIn).conjCut.congr (by exact congrArg BimCat.conjHom (Category.comp_id _).symm))
      (JB).rangeActual_unitAR (JB).scalarClosed_qScale).congr
      (congrArg (fun t => (SpL).actChart (M.leftSide.hostZeta O hV hp pDL pAR) (M.leftSide.unitB O hV hp pAR) ≫
        (t ⊗ₘ BimCat.conjHom t)) (Category.comp_id _)))

open scoped Notation.ExtC Notation.EDagC_3 Notation.UReal_cellJ RNatCell.Notation.SDc RNatCell.Notation.uW

/-- **The host version of the left probe** on the words with the projection letters: the host chart from the cut
probe into the word `W Wᵛ`. -/
abbrev cellHostWFalse :
    cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ false ⟶
      (ExtC).wordObj [false, true] :=
  InducedCategory.homMk (cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫
    ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv))

/-- **The identification of the realized left probe with its host version** (Lemma 15.16): the
adjoint of the realization, the adjoint seed gauge and the host version. -/
abbrev cellHostU_false : (ExtC).wordObj [true, false, true, false] ⟶ (ExtC).wordObj [false, true] :=
  (EDagC).adjoint ((UReal) false).toReal.incl ≫ (EDagC).adjoint ((uW) false) ≫
    cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.jL_2

/-- The host chart of the left probe into `W Wᵛ` is an isometry. -/
theorem cellHostChart_iso_false :
    cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫
      BimCat.adj (cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) = 𝟙 _ :=
  (SpL).hostActChart_iso (M.leftSide.hostZeta_iso O hV hp pDL pAR) (M.leftSide.unitB_iso O hV hp pAR) _
    (BimCat.cutι_iso _ _ _ _ _)

/-- The seed gauge of the left probe is a supported actual map on the words with the projection letters. -/
theorem cellGaugeW_actual_false :
    (uW) false ∈ (ReadWords.extAct (Pre).toShores.read (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).base) (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).j) (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv
      pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).iso) (fun a => (cellRange M xfer O hV hp pDL pAR pL1
      pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).proj)).actual := by
  have e : (uW) false = ReadWords.inlHom (B' := ReadWords.projRead)
      (cellGaugePreFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀) := by
    ext1
    change (SDc false).G.gauge = 𝟙 _ ≫ (SpL).seedData.gauge ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  rw [e]
  exact ReadWords.extAct_inl _ _ _ _ _ _
    (cellGaugePre_actual_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw)

set_option maxHeartbeats 1200000 in
/-- The host version of the left probe is a supported actual map on the words with the projection letters. -/
theorem cellHostW_eq_false :
    cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw =
      ReadWords.inlHom (B' := ReadWords.projRead)
        (cellHostChartPreFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀) ≫
        ((ExtC).W ◁ (ρ_ (ExtC).Wd).inv) := by
  ext1
  change cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) =
    (𝟙 _ ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The position of the realization of the left probe, read in the bimodules, is the position of the left shore. -/
theorem cellUnitReal_pos_hom_false : ((UReal) false).pos.hom = (SDc false).G.p := by
  change 𝟙 _ ≫ (SDc false).G.p ≫ 𝟙 _ = (SDc false).G.p
  rw [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 500000 in
/-- The seed gauge of the left probe has range the cut by the position of its realization. -/
theorem cellGaugeW_range_false :
    (EDagC).adjoint ((uW) false) ≫ (uW) false =
      Chains.unitLeft ((UReal) false).pos ((ExtC).side false).probe.obj := by
  ext1
  have e : (Chains.unitLeft ((UReal) false).pos ((ExtC).side false).probe.obj).hom =
      Chains.unitLeft ((UReal) false).pos.hom (SDc false).X.P := rfl
  rw [e, cellUnitReal_pos_hom_false]
  exact (SDc false).G.gauge_range

/-- The position of the realization of the left probe acts trivially on its cut probe. -/
theorem cellCutLet_pos_false :
    Chains.unitLeft ((UReal) false).pos
      (cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ false) = 𝟙 _ := by
  ext1
  have e : (Chains.unitLeft ((UReal) false).pos
      (cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ false)).hom =
      Chains.unitLeft ((UReal) false).pos.hom (SpL).H.E := rfl
  rw [e, cellUnitReal_pos_hom_false]
  exact (SpL).unitLeft_DF

/-- The host version of the left probe is an isometry. -/
theorem cellHostW_iso_false :
    cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      (EDagC).adjoint (cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ hw) = 𝟙 _ := by
  ext1
  exact Alpha.iso_whiskerLeft_rightUnitor (d := BimCat.bimMonoidalDagger) _
    (cellHostChart_iso_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)

/-- The unit of the left probe on the words with the projection letters, read in the bimodules. -/
theorem cellExtUnit_hom_false : ((ExtC).side false).probe.unit.hom = (SDc false).probe.unit := by
  change 𝟙 _ ≫ (SDc false).probe.unit ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 2800000 in
/-- **The realized unit of the left probe goes to a multiple of the cut coevaluation in its host version**
(Lemma 15.16: the probes are realized keeping their units). -/
theorem cellHostU_unit_false :
    ((ExtC).side false).probe.unit ≫ ((UReal) false).toReal.incl ≫
        cellHostU_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw =
      (hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.rightSupport) •
        Alpha.innerCup (ExtC) ((UReal) false).pos := by
  have e1 : ((UReal) false).toReal.incl ≫ (EDagC).adjoint ((UReal) false).toReal.incl = 𝟙 _ :=
    ((UReal) false).toReal.incl_iso
  erw [reassoc_of% e1]
  ext1
  have hu := (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).unit_hostChart
    ((cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).zeta_unit_smul
      (M.leftSide.hostZeta_unit O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true r₀)) (hadamardClassScale (Fin q))) (jL) (BimCat.cutι_iso _ _ _ _ _)
    (BimCat.cutι_range _ _ _ _ _)
  have hg := (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).unitP_adj_gauge
  have ecap : (ExtC).cap.hom = BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualCoev := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _ = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  have eI : (Alpha.innerCup (ExtC) ((UReal) false).pos).hom =
      (BimCat.adj (ExtC).cap.hom ≫
        (Chains.unitLeft ((UReal) false).pos.hom (carrierData O.res M.L1 hV hp pL1).letter ▷
          BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter)) ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := rfl
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, cellExtUnit_hom_false, ReadWords.dagger_adjoint_hom,
    show ((hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.rightSupport) •
      Alpha.innerCup (ExtC) ((UReal) false).pos).hom =
      (hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.rightSupport) •
        (Alpha.innerCup (ExtC) ((UReal) false).pos).hom from rfl, eI, ecap, cellUnitReal_pos_hom_false]
  change (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).probe.unitP ≫
      BimCat.adj (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).seedData.gauge ≫
      cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) = _
  rw [← Category.assoc, hg, ← Category.assoc]
  erw [hu, BimCat.adj_adj_host]
  rw [Linear.smul_comp]
  rfl

set_option maxHeartbeats 800000 in
/-- The host version of the left probe absorbs the right action of the position of its realization. -/
theorem cellHostW_ract_false :
    cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) false).pos ((ExtC).wordObj [false, true]) =
      cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
  ext1
  have e : (cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) false).pos ((ExtC).wordObj [false, true])).hom =
      (cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv)) ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) false).pos.hom
        ((carrierData O.res M.L1 hV hp pL1).letter ⊗ (BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter ⊗
          𝟙_ _)) := rfl
  rw [e, cellUnitReal_pos_hom_false, Category.assoc, Alpha.whiskerLeft_rightUnitor_ract, ← Category.assoc]
  congr 1
  unfold cellHostChart_false
  rw [Category.assoc]
  erw [(cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).carry_unitRight (jL) (BimCat.cutι_iso _ _ _ _ _)
    (BimCat.cutι_range _ _ _ _ _)]
  rfl

open scoped Notation.Hut_cellJ

variable {Ξ : Type} {side : Ξ → Bool} (X : ∀ x, TotalZeroLift ((ExtC).side (side x)))
  (fix : ∀ x, ((ExtC).side (side x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (side x)).unitPow (X x).n)
  (law : ∀ x, Alpha.AnchorLaw (X x).wordPassage)

open scoped Notation.LF

set_option maxHeartbeats 1300000 in
/-- **The passage of a lift through the realized left probe, on the seed gauge, is its passage through the host
version** (Lemma 15.16: on matching corners the passage of a neutral `X` intertwines this identification, with
the unit anchor at `p`). -/
theorem cellLiftLetter_host_false (x : Ξ) :
    ((X x).range ◁ (uW) false) ≫ ((LF).letters x (.inr (.inl false))).map =
      ((X x).range ◁ cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw) ≫ ((X x).wordPassage [false, true]).map ≫
        ((EDagC).adjoint (cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
          hl₀ r₀ hr₀ hw) ▷ (X x).range) ≫ ((uW) false ▷ (X x).range) := by
  have hract : cellHostU_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) false).pos ((ExtC).wordObj [false, true]) =
      cellHostU_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
    unfold cellHostU_false
    rw [Category.assoc, Category.assoc,
      cellHostW_ract_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  have hnat := Alpha.anchor_host (X x) (law x) ((UReal) false)
    (cellHostU_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (by
      unfold cellHostU_false
      refine ActualClass.comp_mem _ (ActualClass.adjoint_mem _ ((UReal) false).toReal.incl_actual)
        (ActualClass.comp_mem _ (ActualClass.adjoint_mem _
          (cellGaugeW_actual_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw)) ?_)
      rw [cellHostW_eq_false]
      refine ActualClass.comp_mem _ (ReadWords.extAct_inl _ _ _ _ _ _
        (cellHostChartPre_actual_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw)) (ActualClass.whiskerLeft_mem _ _ (Alpha.rightUnitor_inv_mem _)))
    (Hut (side x) false) (ChainData.FamilyLaws.mate (D := ExtC) (S := (ExtC).side) (side x))
    (cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      (side x) false) _
    (cellHostU_unit_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (Alpha.hostU_range _ _
      (cellGaugeW_range_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      _ (cellHostW_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))
    hract
  exact Alpha.letter_gauge_of_natural _ ((UReal) false).toReal.incl_iso _
    (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (cellGaugeW_range_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) _
    (cellHostW_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    _ _ hnat
    (Alpha.liftRange_unitCommutes (X x) (cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw (side x) false))
    (cellCutLet_pos_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

end SymPlGH.Evaluation.Odd.Record
