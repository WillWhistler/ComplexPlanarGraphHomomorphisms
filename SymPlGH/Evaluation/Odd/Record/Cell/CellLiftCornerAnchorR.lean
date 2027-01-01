module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerAnchor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The realized mirror probe of the cell and its host version (Lemma 15.16)

for the mirror probe of the cell, read on the wire along the source identification
(Lemma 15.16).

* `cellHostWTrue`, `cellHostU_true`: the host version of the mirror probe and its identification with the realized
  mirror probe; `cellLiftLetter_host_true`: **the passage of a lift through the realized mirror probe, on the seed
  gauge, is its passage through the host version**.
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

open scoped Notation.Pre Notation.RIn RNatCell.Notation.JB RNatCell.Notation.ChAct

set_option hygiene false in
local notation "SpR" => M.rightSide.shorePkgs O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
  (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)

/-- **The seed gauge of the mirror probe** as a map of the words of the cell. -/
abbrev cellGaugePreTrue :
    @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.D true)) (.letter (.P true)) :=
  InducedCategory.homMk (SpR).seedData.gauge

/-- **The host chart of the mirror probe** as a map of the words of the cell, into `W Wᵛ`. -/
abbrev cellHostChartPreTrue :
    @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.D true)) (.tensor (.letter .W) (.letter .Wd)) :=
  InducedCategory.homMk (cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)

/-- The seed gauge of the mirror probe is a supported actual map (Lemma 15.16). -/
theorem cellGaugePre_actual_true :
    cellGaugePreTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    (cellRangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The host chart of the mirror probe is a supported actual map** (Lemma 15.16: the left action in the S-host
chart and the pad of the shore). -/
theorem cellHostChartPre_actual_true :
    cellHostChartPreTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    ((RIn).hostChart_actual (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1)
      (JB).rangeActual_srcWire
      ((JB).rangeActual_conjCarryR hw (M.outerFamily.slotAt O.sort true r₀) (M.outerFamily.sort_slotAt true r₀)
        (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)
        (M.outerFamily.slotAt O.sort false l₀) (M.outerFamily.sort_slotAt false l₀)
        (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀))
      (JB).rangeActual_unitAL (JB).scalarClosed_qScale)

open scoped Notation.ExtC Notation.EDagC_3 Notation.UReal_cellJ RNatCell.Notation.SDc RNatCell.Notation.uW

/-- **The host version of the mirror probe** on the words with the projection letters: the host chart from the cut
probe into the word `W Wᵛ`. -/
abbrev cellHostWTrue :
    cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ true ⟶
      (ExtC).wordObj [false, true] :=
  InducedCategory.homMk (cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫
    ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv))

/-- **The identification of the realized mirror probe with its host version** (Lemma 15.16): the
adjoint of the realization, the adjoint seed gauge and the host version. -/
abbrev cellHostU_true : (ExtC).wordObj [true, false, true, false] ⟶ (ExtC).wordObj [false, true] :=
  (EDagC).adjoint ((UReal) true).toReal.incl ≫ (EDagC).adjoint ((uW) true) ≫
    cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

open scoped RNatCell.Notation.jRw

/-- The host chart of the mirror probe into `W Wᵛ` is an isometry. -/
theorem cellHostChart_iso_true :
    cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫
      BimCat.adj (cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) = 𝟙 _ :=
  (SpR).hostActChart_iso (M.rightSide.hostZeta_iso O hV hp pDR pAL) (M.rightSide.unitB_iso O hV hp pAL) _
    (M.rightSide.cutCarry_iso O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1 (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1))

/-- The seed gauge of the mirror probe is a supported actual map on the words with the projection letters. -/
theorem cellGaugeW_actual_true :
    (uW) true ∈ (ReadWords.extAct (Pre).toShores.read (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).base) (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).j) (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv
      pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).iso) (fun a => (cellRange M xfer O hV hp pDL pAR pL1
      pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a).proj)).actual := by
  have e : (uW) true = ReadWords.inlHom (B' := ReadWords.projRead)
      (cellGaugePreTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀) := by
    ext1
    change (SDc true).G.gauge = 𝟙 _ ≫ (SpR).seedData.gauge ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl
  rw [e]
  exact ReadWords.extAct_inl _ _ _ _ _ _
    (cellGaugePre_actual_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw)

set_option maxHeartbeats 1200000 in
/-- The host version of the mirror probe is a supported actual map on the words with the projection letters. -/
theorem cellHostW_eq_true :
    cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw =
      ReadWords.inlHom (B' := ReadWords.projRead)
        (cellHostChartPreTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀) ≫
        ((ExtC).W ◁ (ρ_ (ExtC).Wd).inv) := by
  ext1
  change cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) =
    (𝟙 _ ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv)
  rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The position of the realization of the mirror probe, read in the bimodules, is the position of the mirror shore. -/
theorem cellUnitReal_pos_hom_true : ((UReal) true).pos.hom = (SDc true).G.p := by
  change 𝟙 _ ≫ (SDc true).G.p ≫ 𝟙 _ = (SDc true).G.p
  rw [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 500000 in
/-- The seed gauge of the mirror probe has range the cut by the position of its realization. -/
theorem cellGaugeW_range_true :
    (EDagC).adjoint ((uW) true) ≫ (uW) true =
      Chains.unitLeft ((UReal) true).pos ((ExtC).side true).probe.obj := by
  ext1
  have e : (Chains.unitLeft ((UReal) true).pos ((ExtC).side true).probe.obj).hom =
      Chains.unitLeft ((UReal) true).pos.hom (SDc true).X.P := rfl
  rw [e, cellUnitReal_pos_hom_true]
  exact (SDc true).G.gauge_range

/-- The position of the realization of the mirror probe acts trivially on its cut probe. -/
theorem cellCutLet_pos_true :
    Chains.unitLeft ((UReal) true).pos
      (cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ true) = 𝟙 _ := by
  ext1
  have e : (Chains.unitLeft ((UReal) true).pos
      (cellCutLetW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ r₀ true)).hom =
      Chains.unitLeft ((UReal) true).pos.hom (SpR).H.E := rfl
  rw [e, cellUnitReal_pos_hom_true]
  exact (SpR).unitLeft_DF

/-- The host version of the mirror probe is an isometry. -/
theorem cellHostW_iso_true :
    cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      (EDagC).adjoint (cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
        r₀ hr₀ hw) = 𝟙 _ := by
  ext1
  exact Alpha.iso_whiskerLeft_rightUnitor (d := BimCat.bimMonoidalDagger) _
    (cellHostChart_iso_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)

/-- The unit of the mirror probe on the words with the projection letters, read in the bimodules. -/
theorem cellExtUnit_hom_true : ((ExtC).side true).probe.unit.hom = (SDc true).probe.unit := by
  change 𝟙 _ ≫ (SDc true).probe.unit ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 2800000 in
/-- **The realized unit of the mirror probe goes to a multiple of the cut coevaluation in its host version**
(Lemma 15.16: the probes are realized keeping their units). -/
theorem cellHostU_unit_true :
    ((ExtC).side true).probe.unit ≫ ((UReal) true).toReal.incl ≫
        cellHostU_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw =
      (hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.leftSupport) •
        Alpha.innerCup (ExtC) ((UReal) true).pos := by
  have e1 : ((UReal) true).toReal.incl ≫ (EDagC).adjoint ((UReal) true).toReal.incl = 𝟙 _ :=
    ((UReal) true).toReal.incl_iso
  erw [reassoc_of% e1]
  ext1
  have hu := (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).unit_hostChart
    ((cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).zeta_unit_smul
      (M.rightSide.hostZeta_unit O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false l₀)) (hadamardClassScale (Fin q))) (jRw)
          (M.rightSide.cutCarry_iso O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1
            (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1))
    (M.rightSide.cutCarry_range O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1
      (M.toPair.srcWire O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1))
  have hg := (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).unitP_adj_gauge
  have ecap : (ExtC).cap.hom = BimCat.adj (carrierData O.res M.L1 hV hp pL1).letter.dualCoev := by
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _ = _
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    rfl
  have eI : (Alpha.innerCup (ExtC) ((UReal) true).pos).hom =
      (BimCat.adj (ExtC).cap.hom ≫
        (Chains.unitLeft ((UReal) true).pos.hom (carrierData O.res M.L1 hV hp pL1).letter ▷
          BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter)) ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := rfl
  rw [InducedCategory.comp_hom, InducedCategory.comp_hom, cellExtUnit_hom_true, ReadWords.dagger_adjoint_hom,
    show ((hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.leftSupport) •
      Alpha.innerCup (ExtC) ((UReal) true).pos).hom =
      (hadamardClassScale (Fin q) * chartUnitScale (Fin q) pair.leftSupport) •
        (Alpha.innerCup (ExtC) ((UReal) true).pos).hom from rfl, eI, ecap, cellUnitReal_pos_hom_true]
  change (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).probe.unitP ≫
      BimCat.adj (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).seedData.gauge ≫
      cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) = _
  rw [← Category.assoc, hg, ← Category.assoc]
  erw [hu, BimCat.adj_adj_host, Linear.smul_comp]
  rfl

set_option maxHeartbeats 900000 in
/-- The host version of the mirror probe absorbs the right action of the position of its realization. -/
theorem cellHostW_ract_true :
    cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) true).pos ((ExtC).wordObj [false, true]) =
      cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
  ext1
  have e : (cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) true).pos ((ExtC).wordObj [false, true])).hom =
      (cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀ ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv)) ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) true).pos.hom
        ((carrierData O.res M.L1 hV hp pL1).letter ⊗ (BimCat.dualObj (carrierData O.res M.L1 hV hp pL1).letter ⊗
          𝟙_ _)) := rfl
  rw [e, cellUnitReal_pos_hom_true, Category.assoc, Alpha.whiskerLeft_rightUnitor_ract, ← Category.assoc]
  congr 1
  unfold cellHostChart_true
  rw [Category.assoc]
  erw [(cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀).carry_unitRight (jRw)
    (M.rightSide.cutCarry_iso O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1 (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1))
    (M.rightSide.cutCarry_range O hV hp (M.outerFamily.slotAt O.sort false l₀) pR1
      (M.toPair.srcWire O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1))]
  rfl

open scoped Notation.Hut_cellJ

variable {Ξ : Type} {side : Ξ → Bool} (X : ∀ x, TotalZeroLift ((ExtC).side (side x)))
  (fix : ∀ x, ((ExtC).side (side x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (side x)).unitPow (X x).n)
  (law : ∀ x, Alpha.AnchorLaw (X x).wordPassage)

open scoped Notation.LF

set_option maxHeartbeats 1300000 in
/-- **The passage of a lift through the realized mirror probe, on the seed gauge, is its passage through the host
version** (Lemma 15.16: on matching corners the passage of a neutral `X` intertwines this identification, with
the unit anchor at `p`). -/
theorem cellLiftLetter_host_true (x : Ξ) :
    ((X x).range ◁ (uW) true) ≫ ((LF).letters x (.inr (.inl true))).map =
      ((X x).range ◁ cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw) ≫ ((X x).wordPassage [false, true]).map ≫
        ((EDagC).adjoint (cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
          hl₀ r₀ hr₀ hw) ▷ (X x).range) ≫ ((uW) true ▷ (X x).range) := by
  have hract : cellHostU_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw ≫
      SymPlGH.Decision.Spaces.Pair.ract ((UReal) true).pos ((ExtC).wordObj [false, true]) =
      cellHostU_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw := by
    unfold cellHostU_true
    rw [Category.assoc, Category.assoc,
      cellHostW_ract_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  have hnat := Alpha.anchor_host (X x) (law x) ((UReal) true)
    (cellHostU_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (by
      unfold cellHostU_true
      refine ActualClass.comp_mem _ (ActualClass.adjoint_mem _ ((UReal) true).toReal.incl_actual)
        (ActualClass.comp_mem _ (ActualClass.adjoint_mem _
          (cellGaugeW_actual_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw)) ?_)
      rw [cellHostW_eq_true]
      refine ActualClass.comp_mem _ (ReadWords.extAct_inl _ _ _ _ _ _
        (cellHostChartPre_actual_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw)) (ActualClass.whiskerLeft_mem _ _ (Alpha.rightUnitor_inv_mem _)))
    (Hut (side x) true) (ChainData.FamilyLaws.mate (D := ExtC) (S := (ExtC).side) (side x))
    (cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      (side x) true) _
    (cellHostU_unit_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (Alpha.hostU_range _ _
      (cellGaugeW_range_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      _ (cellHostW_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))
    hract
  exact Alpha.letter_gauge_of_natural _ ((UReal) true).toReal.incl_iso _
    (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellGaugeW_range_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) _
    (cellHostW_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    _ _ hnat
    (Alpha.liftRange_unitCommutes (X x) (cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots l₀ hl₀ r₀ hr₀ hw (side x) true))
    (cellCutLet_pos_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

end SymPlGH.Evaluation.Odd.Record
