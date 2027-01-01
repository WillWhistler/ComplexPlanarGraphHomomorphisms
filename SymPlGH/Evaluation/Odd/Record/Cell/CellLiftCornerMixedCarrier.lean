module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerMixedR
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The corner values of the mixed passages of the lifts at the cell (Section 15)

See Section 15.

* `cellMixWord_false`: **the passage of the left probe through `W Wᵛ`, read on its corner and on the host version of
  the corner of the mirror probe, is the cut of the opening of the double fine compression `g` of the four-cycle**;
* `cellMixNu_carrier_false`: the cut maps carry that cut to the opening of `g`;
* `cellLiftCut_hg_false_true`, `cellVacCut_hg_false_true`: **the corner values of the passages of the total-zero and
  vacuum lifts of the left probe through the mirror probe are the openings of `(1 ⊗ P_DD) g (P_DD ⊗ 1)` and
  `(1 ⊗ P₀) g (P₀ ⊗ 1)`**;
* `cellMixWord_true`, `cellMixNu_carrier_true`, `cellLiftCut_hg_true_false`, `cellVacCut_hg_true_false`: the same for
  the lifts of the mirror probe through the left probe, with the double fine compression `g'` of the mirror
  four-cycle.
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
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped RNatCell.Notation.hostc

without_info_trees
open scoped RNatCell.Notation.hostR

without_info_trees
open scoped Notation.AC

without_info_trees
open scoped Notation.IncD

without_info_trees
open scoped Notation.PsiC

without_info_trees
open scoped RNatCell.Notation.jL

without_info_trees
open scoped RNatCell.Notation.jR

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped RNatCell.Notation.CJ

without_info_trees
open scoped RNatCell.Notation.PsJ

without_info_trees
open scoped RNatCell.Notation.PsJJ

without_info_trees
open scoped Notation.PiC

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped RNatCell.Notation.uW

without_info_trees
open scoped RNatCell.Notation.IncC

without_info_trees
open scoped Notation.UFixC

without_info_trees
open scoped Notation.ULawC

without_info_trees
open scoped Notation.LCut

without_info_trees
open scoped Notation.LPow

without_info_trees
open scoped RNatCell.Notation.IPow

without_info_trees
open scoped RNatCell.Notation.PsJJc

without_info_trees
open scoped RNatCell.Notation.PsJcJJ

without_info_trees
open scoped Notation.VLj

without_info_trees
open scoped Notation.VFix

without_info_trees
open scoped Notation.VLaw

without_info_trees
open scoped Notation.PiV

without_info_trees
open scoped Notation.VCut

without_info_trees
open scoped Notation.VPow

without_info_trees
open scoped RNatCell.Notation.HostW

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

set_option maxHeartbeats 1000000 in
/-- The cable of the letter passages of the left probe through `W Wᵛ` is the cable of its chain and its mate. -/
theorem cellExtCable_false :
    ((ReadWords.readPassage (((ExtC).side false).letterPassage false)).cable
      (ReadWords.readPassage (((ExtC).side false).letterPassage true))).map =
      (((Pre).toShores.sh false).S.chainPassage.cable ((Pre).toShores.sh false).S.matePassage).map := by
  simp only [Passage.cable, ReadWords.readPassage]
  rw [cellExtSide_toW_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw,
    cellExtSide_toWd_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  rfl

/-- The cable of the left probe on its corner and on the host version of the mirror corner, as letter passages. -/
theorem cellMixWord_false_cable :
    ((IncC) false ⊗ₘ ((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)) ≫
      ((ReadWords.readPassage (((ExtC).side false).letterPassage false)).cable
        (ReadWords.readPassage (((ExtC).side false).letterPassage true))).map =
      cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ⊗ₘ (IncC) false) := by
  rw [cellExtCable_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  exact cellMixCable_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

/-- The cable of the left probe through `W Wᵛ`, as a cable of its letter passages and the passage of the unit. -/
theorem cellExtCableUnit_false :
    ((ExtC).cablePassage ((ExtC).side false).letterPassage [false, true]).map.hom =
      ((ReadWords.readPassage (((ExtC).side false).letterPassage false)).cable
        ((ReadWords.readPassage (((ExtC).side false).letterPassage true)).cable
          (Passage.throughUnit _))).map := rfl

/-- **The passage of the left probe through `W Wᵛ`, read on its corner and on the host version of the corner of the
mirror probe, is the cut of the opening of the double fine compression `g` of the four-cycle** (Section 15). -/
theorem cellMixWord_false :
    ((IncC) false ⊗ₘ ((IncD) true ≫ ((HostW) true).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side false).letterPassage [false, true]).map.hom =
      cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (((IncD) true ≫ ((HostW) true).hom) ⊗ₘ (IncC) false) := by
  have e : (IncD) true ≫ ((HostW) true).hom =
      ((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀) ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := by
    rw [Category.assoc]
    rfl
  have hC := cellExtCableUnit_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw
  have key := Alpha.cable_unit_corner (ReadWords.readPassage (((ExtC).side false).letterPassage false))
    (ReadWords.readPassage (((ExtC).side false).letterPassage true)) ((IncC) false)
    ((IncD) true ≫ cellHostChart_true M O hV hp pAR pL1 pAL pR1 pRv pDR l₀ r₀)
    (cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixWord_false_cable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
  exact (congrArg₂ (fun x c => ((IncC) false ⊗ₘ x) ≫ c) e hC).trans (key.trans
    (congrArg (fun x => cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
      (x ⊗ₘ (IncC) false)) e.symm))

/-- **The cut maps carry the cut of the opening of `g` to the opening of `g`** (the hypothesis `hν` of
`cellLiftCut_hg_false_true_of`). -/
theorem cellMixNu_carrier_false :
    ((PsiC) false ⊗ₘ (PsiC) true) ≫ tensorOpened O.res hV hp (cellMixHomFalse M) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) =
      cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫ ((PsiC) true ⊗ₘ (PsiC) false) := by
  have hψf := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hψt := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have key : ∀ (ψf : (AC) false ⟶ FO O.res hV hp ((CJ) false) ((PsJ) false))
      (ψt : (AC) true ⟶ FO O.res hV hp ((CJ) true) ((PsJ) true)), ψf = jL → ψt = jR →
      (ψf ⊗ₘ ψt) ≫ tensorOpened O.res hV hp (cellMixHomFalse M) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) =
      cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫ (ψt ⊗ₘ ψf) := by
    intro ψf ψt hf ht
    subst hf ht
    have hk := corner_keep_two (d := BimCat.bimMonoidalDagger) (cellPos_idem' M O hV l₀ r₀)
      (cellPosComm_DL M O hV hp pDL l₀ r₀) (cellPosComm_DR M O hV hp pDR l₀ r₀)
      (cellJA M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellJD M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellMixTOFalse M O hV hp pDL pDR)
    unfold cellMixNuFalse
    rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    exact hk.symm
  exact key _ _ hψf hψt

/-- **The corner value of the passage of the total-zero lift of the left probe through the mirror probe is the opening
of `(1 ⊗ P_DD) g (P_DD ⊗ 1)`**, `g = (J_R^* ⊗ 1) S (1 ⊗ J_R)` the double fine compression of the four-cycle
(Lemma 15.16): the hypothesis `hg` of `cellLiftCut_readsMix_false_true`. -/
theorem cellLiftCut_hg_false_true :
    (LCut false true) ≫ ((PsiC) true ⊗ₘ cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) true) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) true) ((PsJJ) false)
        ((PsJcJJ) false true)).hom =
    (cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) true) hV hp ((PsJJ) false) ((PsJ) true)
        ((PsJJc) false true)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom (cellMixHomFalse M)
        (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) false true) ((PsJcJJ) false true) :=
  cellLiftCut_hg_false_true_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz (cellMixHomFalse M) (cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe
      hpe hVz)
    (cellMixNu_carrier_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellMixWord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

/-- **The corner value of the passage of the vacuum lift of the left probe through the mirror probe is the opening of
`(1 ⊗ P₀) g (P₀ ⊗ 1)`**, `g` the double fine compression of the four-cycle (Lemma 15.16): the hypothesis `hg` of
`cellVacCut_readsMix_false_true`. -/
theorem cellVacCut_hg_false_true :
    (VCut false true) ≫ ((PsiC) true ⊗ₘ ((ρ_ ((AC) false)).hom ≫ (PsiC) false)) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))).hom =
    (((ρ_ ((AC) false)).hom ≫ (PsiC) false) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom (cellMixHomFalse M)
        (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) :=
  cellVacCut_hg_false_true_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz (cellMixHomFalse M) (cellMixNuFalse M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe
      hpe hVz)
    (cellMixNu_carrier_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellMixWord_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

set_option maxHeartbeats 1000000 in
/-- The cable of the letter passages of the mirror probe through `W Wᵛ` is the cable of its chain and its mate. -/
theorem cellExtCable_true :
    ((ReadWords.readPassage (((ExtC).side true).letterPassage false)).cable
      (ReadWords.readPassage (((ExtC).side true).letterPassage true))).map =
      (((Pre).toShores.sh true).S.chainPassage.cable ((Pre).toShores.sh true).S.matePassage).map := by
  simp only [Passage.cable, ReadWords.readPassage]
  rw [cellExtSide_toW_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw,
    cellExtSide_toWd_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  rfl

/-- The cable of the mirror probe on its corner and on the host version of the left corner, as letter passages. -/
theorem cellMixWord_true_cable :
    ((IncC) true ⊗ₘ ((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)) ≫
      ((ReadWords.readPassage (((ExtC).side true).letterPassage false)).cable
        (ReadWords.readPassage (((ExtC).side true).letterPassage true))).map =
      cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ⊗ₘ (IncC) true) := by
  rw [cellExtCable_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw]
  exact cellMixCable_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz

/-- The cable of the mirror probe through `W Wᵛ`, as a cable of its letter passages and the passage of the unit. -/
theorem cellExtCableUnit_true :
    ((ExtC).cablePassage ((ExtC).side true).letterPassage [false, true]).map.hom =
      ((ReadWords.readPassage (((ExtC).side true).letterPassage false)).cable
        ((ReadWords.readPassage (((ExtC).side true).letterPassage true)).cable
          (Passage.throughUnit _))).map := rfl

/-- **The passage of the mirror probe through `W Wᵛ`, read on its corner and on the host version of the corner of the
left probe, is the cut of the opening of the double fine compression `g'` of the mirror four-cycle** (Section 15). -/
theorem cellMixWord_true :
    ((IncC) true ⊗ₘ ((IncD) false ≫ ((HostW) false).hom)) ≫
        ((ExtC).cablePassage ((ExtC).side true).letterPassage [false, true]).map.hom =
      cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
        (((IncD) false ≫ ((HostW) false).hom) ⊗ₘ (IncC) true) := by
  have e : (IncD) false ≫ ((HostW) false).hom =
      ((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀) ≫
      ((carrierData O.res M.L1 hV hp pL1).letter ◁ (ρ_ _).inv) := by
    rw [Category.assoc]
    rfl
  have hC := cellExtCableUnit_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw
  have key := Alpha.cable_unit_corner (ReadWords.readPassage (((ExtC).side true).letterPassage false))
    (ReadWords.readPassage (((ExtC).side true).letterPassage true)) ((IncC) true)
    ((IncD) false ≫ cellHostChart_false M O hV hp pDL pAR pL1 pLv pAL l₀ r₀)
    (cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellMixWord_true_cable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
  exact (congrArg₂ (fun x c => ((IncC) true ⊗ₘ x) ≫ c) e hC).trans (key.trans
    (congrArg (fun x => cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫
      (x ⊗ₘ (IncC) true)) e.symm))

/-- **The cut maps carry the cut of the opening of `g'` to the opening of `g'`** (the hypothesis `hν` of
`cellLiftCut_hg_true_false_of`). -/
theorem cellMixNu_carrier_true :
    ((PsiC) true ⊗ₘ (PsiC) false) ≫ tensorOpened O.res hV hp (cellMixHomTrue M) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) =
      cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫ ((PsiC) false ⊗ₘ (PsiC) true) := by
  have hψf := cellPsiJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hψt := cellPsiJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have key : ∀ (ψf : (AC) false ⟶ FO O.res hV hp ((CJ) false) ((PsJ) false))
      (ψt : (AC) true ⟶ FO O.res hV hp ((CJ) true) ((PsJ) true)), ψf = jL → ψt = jR →
      (ψt ⊗ₘ ψf) ≫ tensorOpened O.res hV hp (cellMixHomTrue M) ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false)) ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) =
      cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz ≫ (ψf ⊗ₘ ψt) := by
    intro ψf ψt hf ht
    subst hf ht
    have hk := corner_keep_two (d := BimCat.bimMonoidalDagger) (cellPos_idem' M O hV l₀ r₀)
      (cellPosComm_DR M O hV hp pDR l₀ r₀) (cellPosComm_DL M O hV hp pDL l₀ r₀)
      (cellJD M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz) (cellJA M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_range M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_range M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz)
      (cellJD_iso M O hV hp pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
      (cellJA_iso M O hV hp pDL pAR pL1 pLv l₀ r₀ hVe hpe hVz) (cellMixTOTrue M O hV hp pDL pDR)
    unfold cellMixNuTrue
    rw [Category.assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    exact hk.symm
  exact key _ _ hψf hψt

/-- **The corner value of the passage of the total-zero lift of the mirror probe through the left probe is the opening
of `(1 ⊗ P_DD) g' (P_DD ⊗ 1)`**, `g' = (J_L^* ⊗ 1) S' (1 ⊗ J_L)` the double fine compression of the mirror
four-cycle (Lemma 15.16): the hypothesis `hg` of
`cellLiftCut_readsMix_true_false`. -/
theorem cellLiftCut_hg_true_false :
    (LCut true false) ≫ ((PsiC) false ⊗ₘ cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) false) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) false) ((PsJJ) true)
        ((PsJcJJ) true false)).hom =
    (cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) false) hV hp ((PsJJ) true) ((PsJ) false)
        ((PsJJc) true false)).hom ≫
      carrierHom O.res hV hp (cornerPairMat_hom (cellMixHomTrue M)
        (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        ((PsJJc) true false) ((PsJcJJ) true false) :=
  cellLiftCut_hg_true_false_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz (cellMixHomTrue M) (cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe
      hpe hVz)
    (cellMixNu_carrier_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellMixWord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

/-- **The corner value of the passage of the vacuum lift of the mirror probe through the left probe is the opening of
`(1 ⊗ P₀) g' (P₀ ⊗ 1)`** (Section 15): the hypothesis `hg` of `cellVacCut_readsMix_true_false`. -/
theorem cellVacCut_hg_true_false :
    (VCut true false) ≫ ((PsiC) false ⊗ₘ ((ρ_ ((AC) true)).hom ≫ (PsiC) true)) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true))).hom =
    (((ρ_ ((AC) true)).hom ≫ (PsiC) true) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))).hom ≫
      carrierHom O.res hV hp (cornerOneMat_hom (cellMixHomTrue M)
        (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) true) ((PsJ) false))
        (passesCarrier_tensor O.res hV hp _ _ ((PsJ) false) ((PsJ) true)) :=
  cellVacCut_hg_true_false_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz (cellMixHomTrue M) (cellMixNuTrue M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe
      hpe hVz)
    (cellMixNu_carrier_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (cellMixWord_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

end SymPlGH.Evaluation.Odd.Record
