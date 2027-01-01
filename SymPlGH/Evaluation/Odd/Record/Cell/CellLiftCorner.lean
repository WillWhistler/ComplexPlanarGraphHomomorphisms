module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerAnchorR
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCornerWords
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passages of the lifts through the probes at the cell, read on the matching corners (Section 15)

Lemma 15.16 (`eP = Pe = e calA`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, with the corner data of the cell, for a
family of total-zero lifts of the two probes of the cell under the anchor rule of Lemma 15.16:

* `cellA`, `cellInc`, `cellIncD`, `cellHostW`: the corners `e calA`, `e calD` of the two shores, their inclusions into
  the probes and into the cut probes, and the host versions of the cut probes in `W Wᵛ`;
* `cellIncD_iso`, `cellIncD_range`, `cellIncD_pad`: the inclusions of the corners into the cut probes are isometries
  with range the cut by the matching position, and their range projections are the identity beside the pad `S = eW`;
* `cellSelfCut`: the cuts of the opened self-exchanges `F(R_L)`, `F(R_R)` by the corners;
* `cellIncPow`, `cellPiA`: the powers of the inclusions and the corner of the projection of a lift;
* `cellLiftPow_corner_of`: **the passage of a lift through a probe, extended to the power of the probe of the lift,
  read on the corners, is `ν` cut by the corner of the projection of the lift**, for every `ν` by which the passage of
  the power through `W Wᵛ` reads on the projected corner of the lift and on the corner of the host version;
* `cellLiftPow_corner_real`: the passage keeps the matching corners (its own compression to them);
* `cellLiftPow_corner`: for a lift through the probe of its own shore, `ν` is the cabled cut self-exchange.
-/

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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.Pre Notation.actc Notation.ExtC Notation.EDagC_2

set_option hygiene false in
local notation "Rl" => Words.real (ReadWords.extRead (actc) (Pre).toShores.read)

open scoped RNatCell.Notation.uW RNatCell.Notation.DW RNatCell.Notation.ePos

/-- **The corners `e calA`, `e calD` of the two shores at the cell** (Lemma 15.16). -/
def cellA : Bool → BimCat (cornerRefFrobenius hV)
  | false => (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).E
  | true => (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).E

open scoped Notation.AC

/-- **The inclusions of the corners into the probes** (Lemma 15.16: `eP = Pe = e calA`). -/
def cellInc : ∀ b : Bool, (AC) b ⟶ Rl ((ExtC).side b).probe.obj
  | false => cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
  | true => cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

/-- **The inclusions of the corners into the cut probes**: `j k^*` cut by `e`. -/
def cellIncD : ∀ b : Bool, (AC) b ⟶ Rl ((DW) b)
  | false => cellIncDFalse M O hV hp pDL pAR pL1 pLv pAL l₀ r₀ hVe hpe hVz
  | true => cellIncDTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

/-- **The host versions of the cut probes** in the word `W Wᵛ` (Section 15). -/
def cellHostW : ∀ b : Bool, (DW) b ⟶ (ExtC).wordObj [false, true]
  | false => cellHostWFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  | true => cellHostWTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- **The cuts of the opened self-exchanges `F(R_L)`, `F(R_R)` by the corners** (Lemma 15.16). -/
def cellSelfCut : ∀ b : Bool, (AC) b ⊗ (AC) b ⟶ (AC) b ⊗ (AC) b
  | false => cellSelfCutFalse M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz
  | true => cellSelfCutTrue M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

open scoped RNatCell.Notation.IncC Notation.IncD RNatCell.Notation.HostW

/-- **The powers of the inclusions of the corners**, into the powers of the probes. -/
abbrev cellIncPow (b : Bool) (n : ℕ) : Alpha.cornerPow ((AC) b) n ⟶ Rl (((ExtC).side b).power n) :=
  Alpha.sideIncPow ((ExtC).side b) ((IncC) b) n

/-- The inclusions of the corners factor through the seed gauges (Lemma 15.16). -/
theorem cellInc_gauge : ∀ b : Bool, (IncC) b = (IncD) b ≫ ((uW) b).hom
  | false => (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).probeFineIncl_gauge
      (cellSquaresL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
  | true => BimCat.shoreDataT_probeFineIncl_gauge (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
      (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
      (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
      (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed
      (M.cellSplitDRight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)

/-- The inclusions of the cell are isometries. -/
theorem cellInc_iso : ∀ b : Bool, (IncC) b ≫ BimCat.adj ((IncC) b) = 𝟙 _
  | false => cellIncA_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
  | true => cellIncB_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

/-- The ranges of the inclusions of the cell are the cuts by the position. -/
theorem cellInc_range : ∀ b : Bool,
    BimCat.adj ((IncC) b) ≫ (IncC) b = Chains.unitLeft (ePos) (Rl ((ExtC).side b).probe.obj)
  | false => cellIncA_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
  | true => cellIncB_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

/-- The position of the cell is idempotent. -/
theorem cellPos_idem_cut : (ePos) ≫ (ePos) = ePos :=
  SymPlGH.Evaluation.Odd.Record.cellPosC_idem ..

/-- The position of the cell commutes with the probes. -/
theorem cellPos_commP : ∀ b : Bool, UnitCommutes (ePos) (Rl ((ExtC).side b).probe.obj)
  | false => by
    rw [cellCutE_eq]
    exact cellCutE_commP M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false
  | true => by
    rw [cellCutE_eq]
    exact cellCutE_commP M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true

/-- The host inclusions of the cell are isometries. -/
theorem cellHostW_iso : ∀ b : Bool, (HostW) b ≫ (EDagC).adjoint ((HostW) b) = 𝟙 _
  | false => cellHostW_iso_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw
  | true => cellHostW_iso_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw

set_option hygiene false in
local notation "IncA" => cellInc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  hw hVe hpe hVz

open scoped Notation.EW

include hl₀ hr₀ hw in
/-- **The inclusions of the corners into the cut probes are isometries.** -/
theorem cellIncD_iso (b : Bool) : (IncD) b ≫ BimCat.adj ((IncD) b) = 𝟙 _ := by
  have hu : ((uW) b).hom ≫ BimCat.adj ((uW) b).hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom
      (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b)
  calc (IncD) b ≫ BimCat.adj ((IncD) b) = (IncD) b ≫ (((uW) b).hom ≫ BimCat.adj ((uW) b).hom) ≫
        BimCat.adj ((IncD) b) := by rw [hu, Category.id_comp]
    _ = (IncA) b ≫ BimCat.adj ((IncA) b) := by
        rw [cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz b, BimCat.adj_comp_bim']
        simp only [Category.assoc]
    _ = 𝟙 _ := cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
        hpe hVz b

set_option maxHeartbeats 500000 in
include hl₀ hr₀ hw in
/-- **The range of the inclusion of the corner into the cut probe is the cut by the matching position.** -/
theorem cellIncD_range (b : Bool) :
    BimCat.adj ((IncD) b) ≫ (IncD) b = Chains.unitLeft (ePos) (Rl ((DW) b)) := by
  have hu : ((uW) b).hom ≫ BimCat.adj ((uW) b).hom = 𝟙 _ :=
    congrArg InducedCategory.Hom.hom
      (cellGaugeW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b)
  calc BimCat.adj ((IncD) b) ≫ (IncD) b = (((uW) b).hom ≫ BimCat.adj ((uW) b).hom) ≫
        (BimCat.adj ((IncD) b) ≫ (IncD) b) ≫ (((uW) b).hom ≫ BimCat.adj ((uW) b).hom) := by
        rw [hu, Category.id_comp, Category.comp_id]
    _ = ((uW) b).hom ≫ (BimCat.adj ((IncA) b) ≫ (IncA) b) ≫ BimCat.adj ((uW) b).hom := by
        rw [cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz b, BimCat.adj_comp_bim']
        simp only [Category.assoc]
    _ = Chains.unitLeft (ePos) (Rl ((DW) b)) := by
        rw [cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
          hpe hVz b, ← Category.assoc, ← Chains.unitLeft_natural, Category.assoc, hu, Category.comp_id]

/-- **The matching position acts trivially on the pad `S = eW`.** -/
theorem cellPad_pos : Chains.unitLeft (ePos) (Rl (EW)) = 𝟙 _ := by
  rw [cellCutE_eq]
  exact Alpha.unitLeft_of_cut (d := BimCat.bimMonoidalDagger)
    (cellPadIM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)

include hw in
/-- **The corners of the cut probes absorb the pad `S = eW`** (Lemma 15.17: the pad is fixed by the matching cut): on
`D_b ⊗ S` the range projection of the inclusion of the corner is the identity. -/
theorem cellIncD_pad (b : Bool) : (BimCat.adj ((IncD) b) ≫ (IncD) b) ▷ Rl (EW) = 𝟙 _ := by
  have hD : UnitCommutes (ePos) (Rl ((DW) b)) := by
    rw [cellCutE_eq]
    exact cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ b
  rw [cellIncD_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz b, Chains.unitLeft_eq_unitRight hD, MoritaWire.unitRight_whisker,
    cellPad_pos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀,
    MonoidalCategory.whiskerLeft_id]

set_option maxHeartbeats 2500000 in
/-- **The passage of each probe through `W Wᵛ`, read on its corner and on the corner of its host version, is the cut
self-exchange** (Lemma 15.16: on matching corners). -/
theorem cellOwnWord : ∀ b : Bool,
    ((IncC) b ⊗ₘ ((IncD) b ≫ ((HostW) b).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side b).letterPassage [false, true]).map.hom =
      cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz b ≫
        (((IncD) b ≫ ((HostW) b).hom) ⊗ₘ (IncC) b)
  | false => by
    have hc : ((ReadWords.readPassage (((ExtC).side false).letterPassage false)).cable
        (ReadWords.readPassage (((ExtC).side false).letterPassage true))).map =
        (((Pre).toShores.sh false).S.chainPassage.cable ((Pre).toShores.sh false).S.matePassage).map := by
      simp only [Passage.cable, ReadWords.readPassage]
      rw [cellExtSide_toW_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw,
        cellExtSide_toWd_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
      rfl
    have h1 : ((IncC) false ⊗ₘ ((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)) ≫
        ((ReadWords.readPassage (((ExtC).side false).letterPassage false)).cable
          (ReadWords.readPassage (((ExtC).side false).letterPassage true))).map =
        cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz false ≫
          (((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ⊗ₘ (IncC) false) := by
      rw [hc]
      exact cellOwnCable_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz
    have e : (IncD) false ≫ ((HostW) false).hom =
        ((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := by
      rw [Category.assoc]
      rfl
    rw [e]
    exact Alpha.cable_unit_corner (ReadWords.readPassage (((ExtC).side false).letterPassage false))
      (ReadWords.readPassage (((ExtC).side false).letterPassage true)) _ _ _ h1
  | true => by
    have hc : ((ReadWords.readPassage (((ExtC).side true).letterPassage false)).cable
        (ReadWords.readPassage (((ExtC).side true).letterPassage true))).map =
        (((Pre).toShores.sh true).S.chainPassage.cable ((Pre).toShores.sh true).S.matePassage).map := by
      simp only [Passage.cable, ReadWords.readPassage]
      rw [cellExtSide_toW_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw,
        cellExtSide_toWd_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
      rfl
    have h1 : ((IncC) true ⊗ₘ ((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)) ≫
        ((ReadWords.readPassage (((ExtC).side true).letterPassage false)).cable
          (ReadWords.readPassage (((ExtC).side true).letterPassage true))).map =
        cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz true ≫
          (((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ⊗ₘ (IncC) true) := by
      rw [hc]
      exact cellOwnCable_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz
    have e : (IncD) true ≫ ((HostW) true).hom =
        ((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ≫
        ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := by
      rw [Category.assoc]
      rfl
    rw [e]
    exact Alpha.cable_unit_corner (ReadWords.readPassage (((ExtC).side true).letterPassage false))
      (ReadWords.readPassage (((ExtC).side true).letterPassage true)) _ _ _ h1

open scoped Notation.Hut_cellJ Notation.UReal_cellJ

variable {Ξ : Type} {side : Ξ → Bool} (X : ∀ x, TotalZeroLift ((ExtC).side (side x)))
  (fix : ∀ x, ((ExtC).side (side x)).unitPow (X x).n ≫ (X x).proj = ((ExtC).side (side x)).unitPow (X x).n)
  (law : ∀ x, Alpha.AnchorLaw (X x).wordPassage)

open scoped Notation.LF

/-- **The corner of the projection of a lift**, `Π_A = incPow P_B incPow^*`. -/
abbrev cellPiA (x : Ξ) : Alpha.cornerPow ((AC) (side x)) (X x).n ⟶ Alpha.cornerPow ((AC) (side x)) (X x).n :=
  cellIncPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      (side x) (X x).n ≫ (X x).proj.hom ≫
    BimCat.adj (cellIncPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz (side x) (X x).n)

open scoped RNatCell.Notation.IPow

set_option hygiene false in
local notation "PiA" => cellPiA M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  hVe hpe hVz X

/-- The passages of a lift through the realized probes, on the seed gauges, are its passages through the host
versions (Lemma 15.16). -/
theorem cellLiftLetter_host (x : Ξ) : ∀ c : Bool,
    ((X x).range ◁ (uW) c) ≫ ((LF).letters x (.inr (.inl c))).map =
      ((X x).range ◁ (HostW) c) ≫ ((X x).wordPassage [false, true]).map ≫
        ((EDagC).adjoint ((HostW) c) ▷ (X x).range) ≫ ((uW) c ▷ (X x).range)
  | false => cellLiftLetter_host_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw X fix law x
  | true => cellLiftLetter_host_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
      hr₀ hw X fix law x

/-- **The passage of a lift through a probe, extended to the power of the probe of the lift, read on the corners**
(Lemma 15.16): for every `ν` by which the passage of the power through `W Wᵛ` reads on the
projected corner of the lift and on the corner of the host version of the probe passed, it is `ν` cut on both sides
by the corner `Π_A` of the projection of the lift. -/
theorem cellLiftPow_corner_of (x : Ξ) (c : Bool)
    (ν : Alpha.cornerPow ((AC) (side x)) (X x).n ⊗ (AC) c ⟶ (AC) c ⊗ Alpha.cornerPow ((AC) (side x)) (X x).n)
    (hR : (((IPow) (side x) (X x).n ≫ (X x).proj.hom) ⊗ₘ ((IncD) c ≫ ((HostW) c).hom)) ≫
        (TotalZeroLift.powerCable ((ExtC).side (side x)) (X x).n [false, true]).map.hom =
      ((PiA) x ▷ (AC) c) ≫ ν ≫ (((IncD) c ≫ ((HostW) c).hom) ⊗ₘ ((IPow) (side x) (X x).n ≫ (X x).proj.hom))) :
    ((IPow) (side x) (X x).n ⊗ₘ (IncC) c) ≫
        (cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law
          x c).hom =
      (((PiA) x ▷ (AC) c) ≫ ν ≫ ((AC) c ◁ (PiA) x)) ≫ ((IncC) c ⊗ₘ (IPow) (side x) (X x).n) :=
  Alpha.liftPow_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side (side x)) ((IncC) (side x)) (X x)
    ((ExtC).side c) ((IncC) c) ((IncD) c) ((uW) c) ((HostW) c) ((LF).letters x (.inr (.inl c))).map ν
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      c)
    (cellHostW_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c)
    (cellLiftLetter_host M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix
      law x c) hR
    (Alpha.sideIncPow_keep (d := BimCat.bimMonoidalDagger) ((ExtC).side (side x)) ((IncC) (side x))
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        (side x))
      (cellPos_idem_cut M O hV l₀ r₀)
      (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side x))
      (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz (side x)) _ _)

/-- **The passage of a lift through the probe of its own shore, extended to the power of that probe, read on the
corners, is the cabled cut self-exchange cut on both sides by the corner of the projection of the lift** (Lemma 15.16:
on matching corners, in the host version the passage is the restriction of the S-host, which on the own fine
subalgebra is the self-passage). -/
theorem cellLiftPow_corner (x : Ξ) :
    ((IPow) (side x) (X x).n ⊗ₘ (IncC) (side x)) ≫
        (cellLiftPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw X fix law
          x (side x)).hom =
      (((PiA) x ▷ (AC) (side x)) ≫
          Alpha.cornerPassPow (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz (side x))
            (X x).n ≫ ((AC) (side x) ◁ (PiA) x)) ≫
        ((IncC) (side x) ⊗ₘ (IPow) (side x) (X x).n) :=
  cellLiftPow_corner_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz X fix law x (side x) _
    (Alpha.sidePow_own_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side (side x)) ((IncC) (side x)) (X x)
      ((IncD) (side x) ≫ ((HostW) (side x)).hom) _
      (cellOwnWord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        (side x))
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        (side x))
      (cellPos_idem_cut M O hV l₀ r₀)
      (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (side x))
      (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz (side x)))

end SymPlGH.Evaluation.Odd.Record
