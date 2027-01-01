module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLaws
public import SymPlGH.Evaluation.Odd.Fine.PresentedPairCross
public import SymPlGH.Evaluation.Odd.Record.FineCutJBraid
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJSelfPassHost
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeLiftSelf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The commutativity of the comparison code on the host letters from the carriers (Lemma 15.17)

See Lemma 15.17.

* `cable_conj_retract`: the cable of two passages of `L` conjugated by a section `i` with retraction `j`
  (`i j = 1`) is the cable of the two conjugated passages;
* `cellJCross`: the crossing of a pair of host letters through a pair at the cell, the cable of two `cellJPair3`;
* `cellJCross_reads`: it is read as the cable of the readings of `cellJPair3`, whose coordinates are the crossing
  `cJCross` of the carriers of a fine cut (`cellJCross_coord`);
* `cJCross_comm_cell`: **the crossing of the pair through the pair fixes the product on `J′ ⊗ J′` at the cell**
  when it does on the carriers of a fine cut of the conjugate-mirror datum (`FineCut.JBraidComm`);
* `RNatCell.jHostComm_of_fine`: **the commutativity of the product on the pair of host letters (`JHostComm`)** from
  that of the carriers of the fine cut of its laws.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section CableConj

without_info_trees
variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- **The cable of two passages conjugated by a section is the cable of the conjugated passages**: for `i : L → H`
and `j : H → L` with `i j = 1`. -/
theorem cable_conj_retract {L H Z₁ Z₂ : 𝒞} (i : L ⟶ H) (j : H ⟶ L) (hij : i ≫ j = 𝟙 L) (P₁ : L ⊗ Z₁ ⟶ Z₁ ⊗ L)
    (P₂ : L ⊗ Z₂ ⟶ Z₂ ⊗ L) :
    (j ▷ (Z₁ ⊗ Z₂)) ≫ ((α_ L Z₁ Z₂).inv ≫ (P₁ ▷ Z₂) ≫ (α_ Z₁ L Z₂).hom ≫ (Z₁ ◁ P₂) ≫ (α_ Z₁ Z₂ L).inv) ≫
        ((Z₁ ⊗ Z₂) ◁ i) =
      (α_ H Z₁ Z₂).inv ≫ (((j ▷ Z₁) ≫ P₁ ≫ (Z₁ ◁ i)) ▷ Z₂) ≫ (α_ Z₁ H Z₂).hom ≫
        (Z₁ ◁ ((j ▷ Z₂) ≫ P₂ ≫ (Z₂ ◁ i))) ≫ (α_ Z₁ Z₂ H).inv := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [← associator_inv_naturality_left_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← comp_whiskerRight, hij, id_whiskerRight, whiskerLeft_id, Category.id_comp,
    associator_inv_naturality_right]

end CableConj

section Corner

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.ΦRg

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.ΦMR

without_info_trees
open scoped Notation.P3C

without_info_trees
open scoped Notation.RgC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "MRC" => cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw h_vv lxfer hVe hpe hVz

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "ΨP" T:max => (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫ ((QCn).Xo ◁ (Φi))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "ΦX" T:max => (α_ ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo (QCn).Xo).inv ≫ ((ΨP T) ▷ (QCn).Xo) ≫
  (α_ (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo) (QCn).Xo).hom ≫ ((QCn).Xo ◁ (ΨP T)) ≫
  (α_ (QCn).Xo (QCn).Xo ((QCn).Xo ⊗ (QCn).Xo)).inv

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-- **The crossing of a pair of host letters through a pair of host letters at the cell**, the cable of two passages
`r_(J,C)` of the pair through one host letter (Lemma 15.17). -/
def cellJCross : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) :=
  (α_ ((Co) ⊗ (Co)) (Co) (Co)).inv ≫ ((P3C) ▷ (Co)) ≫ (α_ (Co) ((Co) ⊗ (Co)) (Co)).hom ≫ ((Co) ◁ (P3C)) ≫
    (α_ (Co) (Co) ((Co) ⊗ (Co))).inv

/-- **The crossing of the pair through the pair is read** as the cable of the readings of `r_(J,C)`. -/
theorem cellJCross_reads {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
          positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC2) (QC2))
      (Detectors.PaddingPresentations.tensor (QC2) (QC2))
      (cellJCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) (ΦX T) := by
  have hP := cellJPair3_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hT
  have k := Fine.readsL₂_pairCross hP
  exact k

/-- **The coordinates of the reading of the crossing of the pair through the pair are the crossing of the carriers**
of a fine cut. -/
theorem cellJCross_coord (c : FineCut d.conjMirror) {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    SymPlGH.Evaluation.Frames.Coord.mat (ΦX T) = PassedCarrier.mat c.cJCross := by
  exact (mat_coordCross _ _).trans ((congrArg crossShape hTc).trans c.mat_cJCross.symm)

set_option maxHeartbeats 750000 in
/-- **The crossing of the pair through the pair fixes the product on `J′ ⊗ J′` at the cell** (Lemma 15.17), when it
does on the carriers of a fine cut of the conjugate-mirror datum. -/
theorem cJCross_comm_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)))
    (hF : c.JBraidComm) :
    ((RgC) ⊗ₘ (RgC)) ≫ cellJCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz ≫ (((RgC) ⊗ₘ (RgC)) ≫ (MRC) ≫ (RgC)) =
      ((RgC) ⊗ₘ (RgC)) ≫ (((RgC) ⊗ₘ (RgC)) ≫ (MRC) ≫ (RgC)) := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hX := cellJCross_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hT
  have hRR := Detectors.PaddingPresentations.readsL₂_tensor hR hR
  have hL := Detectors.PaddingPresentations.readsL₂_comp hRR (Detectors.PaddingPresentations.readsL₂_comp hX hY)
  have hRt := Detectors.PaddingPresentations.readsL₂_comp hRR hY
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hXc := cellJCross_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c hTc
  have hRRc : SymPlGH.Evaluation.Frames.Coord.mat ((ΦRg ΦΛ) ⊗ₘ (ΦRg ΦΛ)) =
      PassedCarrier.mat (c.cJRange ⊗ₘ c.cJRange) :=
    ((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hjW hjW)).trans
      (PassedCarrier.mat_tensorHom _ _).symm
  have hc0 := hF
  unfold FineCut.JBraidComm at hc0
  rw [c.cJMulR_eq_T] at hc0
  exact readsL₂_eq_of_reading_eq hL hRt
    ((((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc hXc)).trans
        (PassedCarrier.mat_comp _ _).symm) hRRc)).trans (PassedCarrier.mat_comp _ _).symm).trans
      ((congrArg PassedCarrier.mat hc0).trans
        (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc hRRc)).trans
          (PassedCarrier.mat_comp _ _).symm).symm))

end Corner

namespace RNatCell

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.HY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.InclY

without_info_trees
open scoped Notation.InclIsoY

without_info_trees
open scoped Notation.JPassY

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.CrossY

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CommY" => cJCross_comm_cell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LamReadsY" => cellJLambda_reads Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LamCoordY" => cellJLambda_coord Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The passage of `X_t ⊗ X_f` through the pair of host letters, conjugated by `j`, is the crossing of the pair
through the pair** at the cell. -/
theorem jWordPass_conj :
    ((EDagY).adjoint (InclY) ▷ (HY)) ≫ ((JPassY).cable (JPassY)).map ≫ ((HY) ◁ (InclY)) = CrossY := by
  have k := cable_conj_retract (InclY) ((EDagY).adjoint (InclY)) (InclIsoY) (JPassY).map (JPassY).map
  exact k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
