module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDReads
public import SymPlGH.Evaluation.Odd.Fine.CornerCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The corner values of the passages of the lifts at the cell as openings of carrier maps (Section 15)

Lemma 15.16.

At the cell of the last pair of slots, with the corners `e calA`, `e calD` of the two shores read into the cut letters
(`cellA`, `cellIncD`) and the cut maps `ψ_b = cellPsiJ b` of the matching corners:

* `cellPsiJ_false`, `cellPsiJ_true`: the cut map of the matching corner is the inclusion of `e calA`, `e calD`;
* `cellPiA_false`, `cellPiA_true`: **the corner of the projection of the total-zero lift is the cut of `P_DD`** through
  `ψ_b`; `cellPiV_false`, `cellPiV_true`: the corner of the projection of the vacuum lift is the cut of the vacuum;
* `cellSelfCut_carrier_false`, `cellSelfCut_carrier_true`: the cut self-exchange is carried by `ψ_b ⊗ ψ_b` to the
  opening of the self-exchange `r` of the shore;
* `cellLiftCorner_own`, `cellVacCorner_own`: the corner value of the passage of a lift through the probe of its own
  shore is the cabled cut self-exchange cut by the corner of the projection of the lift;
* `cellLiftCut_hg_false_false`, `cellLiftCut_hg_true_true`, `cellVacCut_hg_false_false`, `cellVacCut_hg_true_true`:
  **the own corner values are carried by the cut maps to the openings of `(1 ⊗ P_DD) c_r (P_DD ⊗ 1)` and
  `(1 ⊗ P₀) r (P₀ ⊗ 1)`**;
* `cellLiftCut_hg_false_true_of`, `cellLiftCut_hg_true_false_of`, `cellVacCut_hg_false_true_of`,
  `cellVacCut_hg_true_false_of`: the same for the mixed pair from the reading of the
  cable of the chain of the lift's shore on the host version of the other corner by a passage carried to an opened
  natural map.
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

open scoped Notation.Pre RNatCell.Notation.hostc RNatCell.Notation.hostR Notation.AC Notation.IncD Notation.PsiC
  RNatCell.Notation.jL RNatCell.Notation.jR

/-- **The cut map of the matching corner of the left probe is the inclusion of `e calA`.** -/
theorem cellPsiJ_false : (PsiC) false = jL :=
  Alpha.corner_cut_comp (d := BimCat.bimMonoidalDagger) (hostc).k jL (hostc).krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso

/-- **The cut map of the matching corner of the mirror probe is the inclusion of `e calD`.** -/
theorem cellPsiJ_true : (PsiC) true = jR :=
  Alpha.corner_cut_comp (d := BimCat.bimMonoidalDagger) (hostR).k jR (hostR).krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso

open scoped Notation.PLift RNatCell.Notation.CJ RNatCell.Notation.PsJ RNatCell.Notation.PsJJ Notation.PiC

/-- The left `P_DD` as a natural map of the square of the cut carrier. -/
abbrev cellQhomFalse : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) false))
    (M.leftPDD d).P := (M.leftPDD d).hom

/-- The mirror `P_DD` as a natural map of the square of the cut carrier. -/
abbrev cellQhomTrue : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) true))
    (M.rightPDD d).P := (M.rightPDD d).hom

/-- **The corner of the projection of the total-zero lift of the left probe is the cut of its `P_DD`** through the
cut map of the matching corner (Lemma 15.16: the p-part of the induced projection is `P_B` in the
seed gauge). -/
theorem cellPiA_false :
    (PiC) false = ((AC) false ◁ (ρ_ ((AC) false)).hom) ≫
      pairCut O.res hV hp ((CJ) false) ((PsJ) false) ((PsJJ) false) ((PsiC) false)
        (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ≫
      ((AC) false ◁ (ρ_ ((AC) false)).inv) := by
  have hg := M.leftSide.hostComm₂_cutPair (M.leftPDD d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
    pLv (M.outerFamily.sort_slotAt true r₀) (cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false)
  have hpr := cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw false
  have hq := cellPDDE_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have hP : ((PLift) false).proj.hom = (((Pre).toShores.sh false).S.X.P ◁ (ρ_ _).hom) ≫
      ((Pre).toShores.sh false).S.X.descend₂ (((Pre).toShores.sh false).S.X.letters₂ (pairCut O.res hV hp M.DL pDL
        (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (hostc).k (M.leftPDD d).hom)) ≫
      (((Pre).toShores.sh false).S.X.P ◁ (ρ_ _).inv) := by
    have e := congrArg InducedCategory.Hom.hom (hpr.trans hq)
    exact e
  refine (Alpha.corner_pairPower_of (d := BimCat.bimMonoidalDagger) ((Pre).toShores.sh false).S.G
    ((Pre).toShores.sh false).S.he hg ((IncD) false) _
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false) _ hP).trans ?_
  exact congrArg (((AC) false ◁ (ρ_ ((AC) false)).hom) ≫ ·) (pairCut_corner O.res hV hp pDL
    (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (hostc).k ((IncD) false) (M.leftPDD d).hom _)

/-- **The corner of the projection of the total-zero lift of the mirror probe is the cut of its `P_DD`** through the
cut map of the matching corner (Lemma 15.16: the p-part of the induced projection is `P_B` in the
seed gauge). -/
theorem cellPiA_true :
    (PiC) true = ((AC) true ◁ (ρ_ ((AC) true)).hom) ≫
      pairCut O.res hV hp ((CJ) true) ((PsJ) true) ((PsJJ) true) ((PsiC) true)
        (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ≫
      ((AC) true ◁ (ρ_ ((AC) true)).inv) := by
  have hg := M.rightSide.hostComm₂_cutPair (M.rightPDD d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1
    pRv (M.outerFamily.sort_slotAt false l₀) (cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true)
  have hpr := cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw true
  have hq := cellPDDE_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw
  have hP : ((PLift) true).proj.hom = (((Pre).toShores.sh true).S.X.P ◁ (ρ_ _).hom) ≫
      ((Pre).toShores.sh true).S.X.descend₂ (((Pre).toShores.sh true).S.X.letters₂ (pairCut O.res hV hp M.DR pDR
        (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (hostR).k (M.rightPDD d).hom)) ≫
      (((Pre).toShores.sh true).S.X.P ◁ (ρ_ _).inv) := by
    have e := congrArg InducedCategory.Hom.hom (hpr.trans hq)
    exact e
  refine (Alpha.corner_pairPower_of (d := BimCat.bimMonoidalDagger) ((Pre).toShores.sh true).S.G
    ((Pre).toShores.sh true).S.he hg ((IncD) true) _
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true) _ hP).trans ?_
  exact congrArg (((AC) true ◁ (ρ_ ((AC) true)).hom) ≫ ·) (pairCut_corner O.res hV hp pDR
    (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (hostR).k ((IncD) true) (M.rightPDD d).hom _)

/-- The opened self-exchange of the left shore on the square of the cut carrier. -/
abbrev cellRhomFalse : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) false))
    M.leftSide.r := M.leftSide.r_hom

/-- The opened self-exchange of the mirror shore on the square of the cut carrier. -/
abbrev cellRhomTrue : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) true))
    M.rightSide.r := M.rightSide.r_hom

/-- **The cut self-exchange of the left shore is carried by the cut maps of the corner to the opened self-exchange.**
-/
theorem cellSelfCut_carrier_false :
    ((PsiC) false ⊗ₘ (PsiC) false) ≫ tensorOpened O.res hV hp
        (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((PsJ) false) ((PsJ) false) ((PsJJ) false) ((PsJ) false) ((PsJ) false) ((PsJJ) false) =
      cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz false ≫
        ((PsiC) false ⊗ₘ (PsiC) false) := by
  have hψ := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) false) ≫ (PsiC) false = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) false) ((PsJ) false)) := by
    rw [hψ]; exact M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) false ≫ BimCat.adj ((PsiC) false) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
  have e := pairCut_comp_tensor O.res hV hp ((PsJ) false) ((PsJJ) false) ((PsiC) false) hi hr
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  rw [hψ] at e ⊢
  exact e.symm

/-- **The cut self-exchange of the mirror shore is carried by the cut maps of the corner to the opened
self-exchange.** -/
theorem cellSelfCut_carrier_true :
    ((PsiC) true ⊗ₘ (PsiC) true) ≫ tensorOpened O.res hV hp
        (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        ((PsJ) true) ((PsJ) true) ((PsJJ) true) ((PsJ) true) ((PsJ) true) ((PsJJ) true) =
      cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz true ≫ ((PsiC) true ⊗ₘ (PsiC) true) := by
  have hψ := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) true) ≫ (PsiC) true = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) true) ((PsJ) true)) := by
    rw [hψ]; exact M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) true ≫ BimCat.adj ((PsiC) true) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
  have e := pairCut_comp_tensor O.res hV hp ((PsJ) true) ((PsJJ) true) ((PsiC) true) hi hr
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  rw [hψ] at e ⊢
  exact e.symm


open scoped Notation.ExtC RNatCell.Notation.uW RNatCell.Notation.IncC Notation.UFixC Notation.ULawC Notation.LCut
  Notation.LPow RNatCell.Notation.IPow

set_option maxHeartbeats 330000 in
/-- **The corner value of the passage of the total-zero lift of each probe through its own probe** is the cabled cut
self-exchange cut on both sides by the corner of the projection of the lift (Lemma 15.16). -/
theorem cellLiftCorner_own (b : Bool) :
    (LCut b b) = ((PiC) b ▷ (AC) b) ≫ Detectors.Alpha.cornerPassPow
      (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz b) 2 ≫ ((AC) b ◁ (PiC) b) := by
  have hi : letterPow O.res hV ((IncD) b) 2 ≫ (powGauge ((ExtC).side b) ((uW) b) 2).hom = (IPow) b 2 := by
    show ((IncD) b ⊗ₘ ((IncD) b ⊗ₘ 𝟙 _)) ≫ (((uW) b).hom ⊗ₘ (((uW) b).hom ⊗ₘ 𝟙 _)) =
      (IncC) b ⊗ₘ ((IncC) b ⊗ₘ 𝟙 _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz b]
  exact Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) b) 2)
    (powGauge ((ExtC).side b) ((uW) b) 2).hom ((IncD) b) ((uW) b).hom (LPow b b).hom _ ((IPow) b 2) ((IncC) b) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      b).symm
    (cellLiftPow_corner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz (side := id) (PLift) (UFixC) (ULawC) b)
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz b)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side b) ((IncC) b)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        b) 2)

open scoped RNatCell.Notation.PsJJc RNatCell.Notation.PsJcJJ

/-- **The corner value of the passage of the total-zero lift of the left probe through its own probe is the opening of
`(1 ⊗ P_DD) c_r (P_DD ⊗ 1)`**, carried by the cut maps of the square and of the corner (Lemma 15.16: the self-passage on
the own fine subalgebra), the hypothesis `hg` of `cellLiftCut_readsMix_false_false`. -/
theorem cellLiftCut_hg_false_false :
    (LCut false false) ≫ ((PsiC) false ⊗ₘ cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) false) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) false) ((PsJJ) false)
        ((PsJcJJ) false false)).hom =
    (cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) false) hV hp ((PsJJ) false) ((PsJ) false)
        ((PsJJc) false false)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom
        (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) false false) ((PsJcJJ) false false) := by
  have hK := cellLiftCorner_own M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz false
  rw [cellPiA_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) false) ≫ (PsiC) false = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) false) ((PsJ) false)) := by
    rw [hψ]; exact M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) false ≫ BimCat.adj ((PsiC) false) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerPow_carrier O.res hV hp ((PsJ) false) ((PsJJ) false) ((PsJ) false) ((PsJJ) false) ((PsJJ) false)
    ((PsJJc) false false) ((PsJcJJ) false false) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJJ) false))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJJ) false))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJJ) false) ((PsJ) false))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJJ) false) ((PsJ) false)) ((PsiC) false) ((PsiC) false) hi hr
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz false)
    (cellSelfCut_carrier_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)

/-- **The corner value of the passage of the total-zero lift of the mirror probe through its own probe is the opening of
`(1 ⊗ P_DD) c_r (P_DD ⊗ 1)`**, carried by the cut maps of the square and of the corner (Lemma 15.16: the self-passage on
the own fine subalgebra), the hypothesis `hg` of `cellLiftCut_readsMix_true_true`. -/
theorem cellLiftCut_hg_true_true :
    (LCut true true) ≫ ((PsiC) true ⊗ₘ cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) true) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) true) ((PsJJ) true)
        ((PsJcJJ) true true)).hom =
    (cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) true) hV hp ((PsJJ) true) ((PsJ) true)
        ((PsJJc) true true)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom
        (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) true true) ((PsJcJJ) true true) := by
  have hK := cellLiftCorner_own M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz true
  rw [cellPiA_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) true) ≫ (PsiC) true = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) true) ((PsJ) true)) := by
    rw [hψ]; exact M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) true ≫ BimCat.adj ((PsiC) true) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerPow_carrier O.res hV hp ((PsJ) true) ((PsJJ) true) ((PsJ) true) ((PsJJ) true) ((PsJJ) true)
    ((PsJJc) true true) ((PsJcJJ) true true) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJJ) true))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJJ) true))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJJ) true) ((PsJ) true))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJJ) true) ((PsJ) true)) ((PsiC) true) ((PsiC) true) hi hr
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz true)
    (cellSelfCut_carrier_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)


open scoped Notation.VLj Notation.VFix Notation.VLaw Notation.PiV Notation.VCut Notation.VPow

/-- The vacuum of the left fine strand as a natural map of the cut carrier. -/
abbrev cellVhomFalse : CodeFamily.Carrier.Hom ((CJ) false) ((CJ) false) (d.vacuumProj false) := (M.leftVacuum d).hom

/-- The vacuum of the mirror fine strand as a natural map of the cut carrier. -/
abbrev cellVhomTrue : CodeFamily.Carrier.Hom ((CJ) true) ((CJ) true) (d.vacuumProj true) := (M.rightVacuum d).hom

/-- **The corner of the projection of the vacuum lift of the left probe is the cut of the opened vacuum**, whiskered by
the unit (Lemmas 15.16 and 15.17). -/
theorem cellPiV_false :
    (PiV) false = ((PsiC) false ≫ carrierHom O.res hV hp
      (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((PsJ) false) ((PsJ) false) ≫ BimCat.adj ((PsiC) false)) ▷ 𝟙_ _ := by
  have hg := M.leftSide.vacCut_hostComm (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
    pLv (M.outerFamily.sort_slotAt true r₀)
  have hpr := cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw false
  have hP : ((VLj) false).proj.hom = (𝟙 _ ≫ ((Pre).toShores.sh false).S.X.descend
      (M.leftSide.vacCut (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true r₀)) ≫ 𝟙 _) ▷ 𝟙_ _ := by
    have e := congrArg InducedCategory.Hom.hom hpr
    exact e
  refine (Alpha.corner_descend_one (d := BimCat.bimMonoidalDagger) ((Pre).toShores.sh false).S.G
    ((Pre).toShores.sh false).S.he hg ((IncD) false) _
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false) _ hP).trans ?_
  congr 1
  change (IncD) false ≫ ((hostc).k ≫ _ ≫ BimCat.adj (hostc).k) ≫ BimCat.adj ((IncD) false) = _
  rw [BimCat.adj_comp_bim']
  simp only [Category.assoc]
  rfl

/-- **The corner of the projection of the vacuum lift of the mirror probe is the cut of the opened vacuum**, whiskered
by the unit (Lemmas 15.16 and 15.17). -/
theorem cellPiV_true :
    (PiV) true = ((PsiC) true ≫ carrierHom O.res hV hp
      (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((PsJ) true) ((PsJ) true) ≫ BimCat.adj ((PsiC) true)) ▷ 𝟙_ _ := by
  have hg := M.rightSide.vacCut_hostComm (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1
    pRv (M.outerFamily.sort_slotAt false l₀)
  have hpr := cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw true
  have hP : ((VLj) true).proj.hom = (𝟙 _ ≫ ((Pre).toShores.sh true).S.X.descend
      (M.rightSide.vacCut (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false l₀)) ≫ 𝟙 _) ▷ 𝟙_ _ := by
    have e := congrArg InducedCategory.Hom.hom hpr
    exact e
  refine (Alpha.corner_descend_one (d := BimCat.bimMonoidalDagger) ((Pre).toShores.sh true).S.G
    ((Pre).toShores.sh true).S.he hg ((IncD) true) _
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true) _ hP).trans ?_
  congr 1
  change (IncD) true ≫ ((hostR).k ≫ _ ≫ BimCat.adj (hostR).k) ≫ BimCat.adj ((IncD) true) = _
  rw [BimCat.adj_comp_bim']
  simp only [Category.assoc]
  rfl

/-- **The corner value of the passage of the vacuum lift of each probe through its own probe** is the cabled cut
self-exchange cut on both sides by the corner of the projection of the lift (Lemma 15.16). -/
theorem cellVacCorner_own (b : Bool) :
    (VCut b b) = ((PiV) b ▷ (AC) b) ≫ Detectors.Alpha.cornerPassPow
      (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz b) 1 ≫ ((AC) b ◁ (PiV) b) := by
  have hi : letterPow O.res hV ((IncD) b) 1 ≫ (powGauge ((ExtC).side b) ((uW) b) 1).hom = (IPow) b 1 := by
    show ((IncD) b ⊗ₘ 𝟙 _) ≫ (((uW) b).hom ⊗ₘ 𝟙 _) = (IncC) b ⊗ₘ 𝟙 _
    rw [tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz b]
  exact Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) b) 1)
    (powGauge ((ExtC).side b) ((uW) b) 1).hom ((IncD) b) ((uW) b).hom (VPow b b).hom _ ((IPow) b 1) ((IncC) b) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      b).symm
    (cellLiftPow_corner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz (side := id) (VLj) (VFix) (VLaw) b)
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz b)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side b) ((IncC) b)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        b) 1)

/-- **The corner value of the passage of the vacuum lift of the left probe through its own probe is the opening of
`(1 ⊗ P₀) r (P₀ ⊗ 1)`**, carried by the cut maps of the corner (Lemma 15.16), the hypothesis `hg`
of `cellVacCut_readsMix_false_false`. -/
theorem cellVacCut_hg_false_false :
    (VCut false false) ≫ ((PsiC) false ⊗ₘ ((ρ_ ((AC) false)).hom ≫ (PsiC) false)) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false) ((PsJJ) false)).hom =
    (((ρ_ ((AC) false)).hom ≫ (PsiC) false) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false) ((PsJJ) false)).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom
        (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJ) false) ((PsJJ) false) := by
  have hK := cellVacCorner_own M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz false
  rw [cellPiV_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) false) ≫ (PsiC) false = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) false) ((PsJ) false)) := by
    rw [hψ]; exact M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) false ≫ BimCat.adj ((PsiC) false) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerOne_carrier O.res hV hp ((PsJ) false) ((PsJ) false) ((PsJJ) false) ((PsJJ) false) ((PsiC) false)
    ((PsiC) false) hi hr
    (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz false)
    (cellSelfCut_carrier_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)

/-- **The corner value of the passage of the vacuum lift of the mirror probe through its own probe is the opening of
`(1 ⊗ P₀) r (P₀ ⊗ 1)`**, carried by the cut maps of the corner (Lemma 15.16), the hypothesis `hg`
of `cellVacCut_readsMix_true_true`. -/
theorem cellVacCut_hg_true_true :
    (VCut true true) ≫ ((PsiC) true ⊗ₘ ((ρ_ ((AC) true)).hom ≫ (PsiC) true)) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true) ((PsJJ) true)).hom =
    (((ρ_ ((AC) true)).hom ≫ (PsiC) true) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true) ((PsJJ) true)).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom
        (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
        (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJ) true) ((PsJJ) true) := by
  have hK := cellVacCorner_own M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz true
  rw [cellPiV_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) true) ≫ (PsiC) true = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) true) ((PsJ) true)) := by
    rw [hψ]; exact M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have hi : (PsiC) true ≫ BimCat.adj ((PsiC) true) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerOne_carrier O.res hV hp ((PsJ) true) ((PsJ) true) ((PsJJ) true) ((PsJJ) true) ((PsiC) true)
    ((PsiC) true) hi hr
    (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellSelfCut M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz true)
    (cellSelfCut_carrier_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)

open scoped RNatCell.Notation.HostW

set_option maxHeartbeats 520000 in
/-- **The corner value of the passage of the total-zero lift of the left probe through the mirror probe is the opening
of
`(1 ⊗ P_DD) c_g (P_DD ⊗ 1)`** (Lemma 15.16), the
hypothesis `hg` of `cellLiftCut_readsMix_false_true`, for every passage `ν` of the corners by which the cable of the
chain of
the left shore and its mate through `W Wᵛ` reads on the corner of its probe and on the host version of the corner of the
mirror probe, and which the cut maps carry to the opening of a natural map `g`. -/
theorem cellLiftCut_hg_false_true_of {g : Matrix _ _ ℂ}
    (hgm : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) false)) g)
    (ν : (AC) false ⊗ (AC) true ⟶ (AC) true ⊗ (AC) false)
    (hν : ((PsiC) false ⊗ₘ (PsiC) true) ≫ tensorOpened O.res hV hp hgm ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) = ν ≫ ((PsiC) true ⊗ₘ (PsiC) false))
    (hhost : ((IncC) false ⊗ₘ ((IncD) true ≫ ((HostW) true).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side false).letterPassage [false, true]).map.hom =
      ν ≫ (((IncD) true ≫ ((HostW) true).hom) ⊗ₘ (IncC) false)) :
    (LCut false true) ≫ ((PsiC) true ⊗ₘ cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) true) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) true) ((PsJJ) false)
        ((PsJcJJ) false true)).hom =
    (cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) true) hV hp ((PsJJ) false) ((PsJ) true)
        ((PsJJc) false true)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom hgm
        (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) false true) ((PsJcJJ) false true) := by
  have hR := Alpha.sidePow_own_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side false) ((IncC) false) ((PLift) false)
    ((IncD) true ≫ ((HostW) true).hom) ν hhost
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false)
    (cellPos_idem_cut M O hV l₀ r₀)
    (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz false)
  have hcorner := cellLiftPow_corner_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz (side := id) (PLift) (UFixC) (ULawC) false true _ hR
  have hi : letterPow O.res hV ((IncD) false) 2 ≫ (powGauge ((ExtC).side false) ((uW) false) 2).hom = (IPow) false 2
    := by
    show ((IncD) false ⊗ₘ ((IncD) false ⊗ₘ 𝟙 _)) ≫ (((uW) false).hom ⊗ₘ (((uW) false).hom ⊗ₘ 𝟙 _)) =
      (IncC) false ⊗ₘ ((IncC) false ⊗ₘ 𝟙 _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz false]
  have hK := Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) false) 2)
    (powGauge ((ExtC).side false) ((uW) false) 2).hom ((IncD) true) ((uW) true).hom (LPow false true).hom _ ((IPow)
      false 2) ((IncC) true) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true).symm hcorner
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side false) ((IncC) false)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        false) 2)
  change (LCut false true) = _ at hK
  rw [cellPiA_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) false) ≫ (PsiC) false = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) false) ((PsJ) false)) := by
    rw [hψ]; exact M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have hiso : (PsiC) false ≫ BimCat.adj ((PsiC) false) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerPow_carrier O.res hV hp ((PsJ) false) ((PsJJ) false) ((PsJ) true)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJJc) false true) ((PsJcJJ) false true)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ)
      true)))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ)
      false)))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ)
      false))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ)
      false))
    ((PsiC) false) ((PsiC) true) hiso hr (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
    (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) hgm ν hν
set_option maxHeartbeats 520000 in
/-- **The corner value of the passage of the total-zero lift of the mirror probe through the left probe is the opening
of
`(1 ⊗ P_DD) c_g (P_DD ⊗ 1)`** (Lemma 15.16), the
hypothesis `hg` of `cellLiftCut_readsMix_true_false`, for every passage `ν` of the corners by which the cable of the
chain of
the mirror shore and its mate through `W Wᵛ` reads on the corner of its probe and on the host version of the corner of
the
left probe, and which the cut maps carry to the opening of a natural map `g`. -/
theorem cellLiftCut_hg_true_false_of {g : Matrix _ _ ℂ}
    (hgm : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) true)) g)
    (ν : (AC) true ⊗ (AC) false ⟶ (AC) false ⊗ (AC) true)
    (hν : ((PsiC) true ⊗ₘ (PsiC) false) ≫ tensorOpened O.res hV hp hgm ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) = ν ≫ ((PsiC) false ⊗ₘ (PsiC) true))
    (hhost : ((IncC) true ⊗ₘ ((IncD) false ≫ ((HostW) false).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side true).letterPassage [false, true]).map.hom =
      ν ≫ (((IncD) false ≫ ((HostW) false).hom) ⊗ₘ (IncC) true)) :
    (LCut true false) ≫ ((PsiC) false ⊗ₘ cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) false) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) false) ((PsJJ) true)
        ((PsJcJJ) true false)).hom =
    (cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) false) hV hp ((PsJJ) true) ((PsJ) false)
        ((PsJJc) true false)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom hgm
        (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) true false) ((PsJcJJ) true false) := by
  have hR := Alpha.sidePow_own_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side true) ((IncC) true) ((PLift) true)
    ((IncD) false ≫ ((HostW) false).hom) ν hhost
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true)
    (cellPos_idem_cut M O hV l₀ r₀)
    (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz true)
  have hcorner := cellLiftPow_corner_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz (side := id) (PLift) (UFixC) (ULawC) true false _ hR
  have hi : letterPow O.res hV ((IncD) true) 2 ≫ (powGauge ((ExtC).side true) ((uW) true) 2).hom = (IPow) true 2 := by
    show ((IncD) true ⊗ₘ ((IncD) true ⊗ₘ 𝟙 _)) ≫ (((uW) true).hom ⊗ₘ (((uW) true).hom ⊗ₘ 𝟙 _)) =
      (IncC) true ⊗ₘ ((IncC) true ⊗ₘ 𝟙 _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz true]
  have hK := Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) true) 2)
    (powGauge ((ExtC).side true) ((uW) true) 2).hom ((IncD) false) ((uW) false).hom (LPow true false).hom _ ((IPow)
      true 2) ((IncC) false) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false).symm hcorner
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side true) ((IncC) true)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        true) 2)
  change (LCut true false) = _ at hK
  rw [cellPiA_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) true) ≫ (PsiC) true = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) true) ((PsJ) true)) := by
    rw [hψ]; exact M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have hiso : (PsiC) true ≫ BimCat.adj ((PsiC) true) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerPow_carrier O.res hV hp ((PsJ) true) ((PsJJ) true) ((PsJ) false)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJJc) true false) ((PsJcJJ) true false)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ)
      false)))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ)
      true)))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ)
      true))
    (passesCarrier_tensor O.res hV hp _ _ (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ)
      true))
    ((PsiC) true) ((PsiC) false) hiso hr (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
    (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) hgm ν hν

set_option maxHeartbeats 310000 in
/-- **The corner value of the passage of the vacuum lift of the left probe through the mirror probe is the opening of
`(1 ⊗ P₀) g (P₀ ⊗ 1)`** (Lemma 15.16), the
hypothesis `hg` of `cellVacCut_readsMix_false_true`, for every passage `ν` of the corners by which the cable of the
chain of the left shore and its mate through `W Wᵛ` reads on the corner of its probe and on the host version of the
corner of the mirror probe, and which the cut maps carry to the opening of a natural map `g`. -/
theorem cellVacCut_hg_false_true_of {g : Matrix _ _ ℂ}
    (hgm : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) false)) g)
    (ν : (AC) false ⊗ (AC) true ⟶ (AC) true ⊗ (AC) false)
    (hν : ((PsiC) false ⊗ₘ (PsiC) true) ≫ tensorOpened O.res hV hp hgm ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) = ν ≫ ((PsiC) true ⊗ₘ (PsiC) false))
    (hhost : ((IncC) false ⊗ₘ ((IncD) true ≫ ((HostW) true).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side false).letterPassage [false, true]).map.hom =
      ν ≫ (((IncD) true ≫ ((HostW) true).hom) ⊗ₘ (IncC) false)) :
    (VCut false true) ≫ ((PsiC) true ⊗ₘ ((ρ_ ((AC) false)).hom ≫ (PsiC) false)) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))).hom =
    (((ρ_ ((AC) false)).hom ≫ (PsiC) false) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom hgm
        (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) := by
  have hR := Alpha.sidePow_own_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side false) ((IncC) false) ((VLj) false)
    ((IncD) true ≫ ((HostW) true).hom) ν hhost
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false)
    (cellPos_idem_cut M O hV l₀ r₀)
    (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz false)
  have hcorner := cellLiftPow_corner_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz (side := id) (VLj) (VFix) (VLaw) false true _ hR
  have hi : letterPow O.res hV ((IncD) false) 1 ≫ (powGauge ((ExtC).side false) ((uW) false) 1).hom = (IPow) false 1
    := by
    show ((IncD) false ⊗ₘ 𝟙 _) ≫ (((uW) false).hom ⊗ₘ 𝟙 _) = (IncC) false ⊗ₘ 𝟙 _
    rw [tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz false]
  have hK := Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) false) 1)
    (powGauge ((ExtC).side false) ((uW) false) 1).hom ((IncD) true) ((uW) true).hom (VPow false true).hom _ ((IPow)
      false 1) ((IncC) true) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true).symm hcorner
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side false) ((IncC) false)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        false) 1)
  change (VCut false true) = _ at hK
  rw [cellPiV_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) false) ≫ (PsiC) false = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) false) ((PsJ) false)) := by
    rw [hψ]; exact M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz
  have hiso : (PsiC) false ≫ BimCat.adj ((PsiC) false) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerOne_carrier O.res hV hp ((PsJ) false) ((PsJ) true)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsiC) false) ((PsiC) true) hiso hr
    (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) hgm ν hν
set_option maxHeartbeats 310000 in
/-- **The corner value of the passage of the vacuum lift of the mirror probe through the left probe is the opening of
`(1 ⊗ P₀) g (P₀ ⊗ 1)`** (Lemma 15.16), the
hypothesis `hg` of `cellVacCut_readsMix_true_false`, for every passage `ν` of the corners by which the cable of the
chain of the mirror shore and its mate through `W Wᵛ` reads on the corner of its probe and on the host version of the
corner of the left probe, and which the cut maps carry to the opening of a natural map `g`. -/
theorem cellVacCut_hg_true_false_of {g : Matrix _ _ ℂ}
    (hgm : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) true)) g)
    (ν : (AC) true ⊗ (AC) false ⟶ (AC) false ⊗ (AC) true)
    (hν : ((PsiC) true ⊗ₘ (PsiC) false) ≫ tensorOpened O.res hV hp hgm ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) = ν ≫ ((PsiC) false ⊗ₘ (PsiC) true))
    (hhost : ((IncC) true ⊗ₘ ((IncD) false ≫ ((HostW) false).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side true).letterPassage [false, true]).map.hom =
      ν ≫ (((IncD) false ≫ ((HostW) false).hom) ⊗ₘ (IncC) true)) :
    (VCut true false) ≫ ((PsiC) false ⊗ₘ ((ρ_ ((AC) true)).hom ≫ (PsiC) true)) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))).hom =
    (((ρ_ ((AC) true)).hom ≫ (PsiC) true) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom hgm
        (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) := by
  have hR := Alpha.sidePow_own_corner (d := BimCat.bimMonoidalDagger) ((ExtC).side true) ((IncC) true) ((VLj) true)
    ((IncD) false ≫ ((HostW) false).hom) ν hhost
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      true)
    (cellPos_idem_cut M O hV l₀ r₀)
    (cellPos_commP M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellInc_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz true)
  have hcorner := cellLiftPow_corner_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz (side := id) (VLj) (VFix) (VLaw) true false _ hR
  have hi : letterPow O.res hV ((IncD) true) 1 ≫ (powGauge ((ExtC).side true) ((uW) true) 1).hom = (IPow) true 1 := by
    show ((IncD) true ⊗ₘ 𝟙 _) ≫ (((uW) true).hom ⊗ₘ 𝟙 _) = (IncC) true ⊗ₘ 𝟙 _
    rw [tensorHom_comp_tensorHom, Category.comp_id,
      ← cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz true]
  have hK := Alpha.corner_value_of (d := BimCat.bimMonoidalDagger) (letterPow O.res hV ((IncD) true) 1)
    (powGauge ((ExtC).side true) ((uW) true) 1).hom ((IncD) false) ((uW) false).hom (VPow true false).hom _ ((IPow)
      true 1) ((IncC) false) hi
    (cellInc_gauge M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false).symm hcorner
    (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
      false)
    (Alpha.sideIncPow_iso (d := BimCat.bimMonoidalDagger) ((ExtC).side true) ((IncC) true)
      (cellInc_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz
        true) 1)
  change (VCut true false) = _ at hK
  rw [cellPiV_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
    hVz] at hK
  have hψ := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hr : BimCat.adj ((PsiC) true) ≫ (PsiC) true = unitLeft (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀)
      (FO O.res hV hp ((CJ) true) ((PsJ) true)) := by
    rw [hψ]; exact M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz
  have hiso : (PsiC) true ≫ BimCat.adj ((PsiC) true) = 𝟙 _ := by
    rw [hψ]; exact (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).iso
  refine (congrArg (· ≫ _) hK).trans ?_
  exact cornerOne_carrier O.res hV hp ((PsJ) true) ((PsJ) false)
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))
    (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsiC) true) ((PsiC) false) hiso hr
    (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) hgm ν hν

end SymPlGH.Evaluation.Odd.Record
