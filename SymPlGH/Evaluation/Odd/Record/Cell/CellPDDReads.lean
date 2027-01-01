module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacLaws
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamPadding
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The readings of the total-zero lifts at the cell of the last pair of slots (Lemma 15.16)

Lemma 15.16 (the padding: the free presentations of the cut probe through the padded words;
the construction of the lift of `P_B B`, the range of the projection that `P_B` induces on the word in `P`),
for `B = D D` and `P_B` the total-zero pair `P_DD`, at the two probes of the cell whose shores are kept
last (Lemma 15.17), on the chains of the cell with the projection letters (`cellExt`).

* `cellPDDE_false_eq`, `cellPDDE_true_eq`: the total-zero pair of each probe on the square of the probe is the descent
  of the cut of `P_DD` on the two letters of the probe, read through the right unitor of the second letter
  (`Shores.inlHom_pairPower`);
* `cellPDDΦL`, `cellPDDΦR`: the total-zero pairs of the two fine strands as coordinate projections of the padded
  coordinates of `P²`;
* `cellPDDLift_reads_false`, `cellPDDLift_reads_true`: **both presentations of `P²` read the projection of the
  total-zero lift of each probe as the total-zero pair**: the cut of `P_DD` commutes with the cabled host passage
  (`ShoreSide.hostComm₂_cutPair`) and is read by the two-fold presentations of the cut as `P_DD` (`pairCut_reads`,
  `pairCut_readsR`), so the padded presentations of `P ⊗ P` read its descent as `P_DD`
  (`Shores.extPadding_tensor_readsL`, `Shores.extPadding_tensor_readsR`), and those of `P (P 𝟙)` through the right
  unitor (`PaddingPresentations.readsL_tensor_tensor_unit`, `PaddingPresentations.readsR_tensor_tensor_unit`).
-/

@[expose] public section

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

open scoped Notation.Pre Notation.actc Notation.rlc Notation.ExtC RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hsdc RNatCell.Notation.hostR RNatCell.Notation.hsdR Notation.PRC
  Notation.PLift RNatCell.Notation.PadL RNatCell.Notation.PadR

/-! ### The left probe -/

/-- **The total-zero pair of the left probe on the square of the probe is the descent of the cut of `P_DD`** on the two
letters of the probe, read through the right unitor of the second letter. -/
theorem cellPDDE_false_eq :
    cellPDDE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false =
      ((Pre).toShores.inlProbe false (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe false (PRC))).hom) ≫
        (InducedCategory.homMk (((Pre).toShores.sh false).S.X.descend₂ (((Pre).toShores.sh false).S.X.letters₂
          (pairCut O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) (hostc).k
            (M.leftPDD d).hom))) :
          (Pre).toShores.inlProbe false (PRC) ⊗ (Pre).toShores.inlProbe false (PRC) ⟶
            (Pre).toShores.inlProbe false (PRC) ⊗ (Pre).toShores.inlProbe false (PRC)) ≫
        ((Pre).toShores.inlProbe false (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe false (PRC))).inv) :=
  (Pre).toShores.inlHom_pairPower false _

/-- **The total-zero pair of the left fine strand as a coordinate projection** of the padded coordinates of `P²`. -/
abbrev cellPDDΦL : (PadL).toPaddingData.Xo ⊗ ((PadL).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) ⟶
    (PadL).toPaddingData.Xo ⊗ ((PadL).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  rightUnitorConj (Coord.ofMat (X := (PadL).toPaddingData.Xo ⊗ (PadL).toPaddingData.Xo)
    (Y := (PadL).toPaddingData.Xo ⊗ (PadL).toPaddingData.Xo) (M.leftPDD d).P)

/-- **Both presentations of `P²` read the projection of the total-zero lift of the left probe as the total-zero
pair** (Lemma 15.16). -/
theorem cellPDDLift_reads_false :
    (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) ((PLift) false).n).ReadsL ((PLift) false).proj
      (cellPDDΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side false) (PadL) ((PLift) false).n).ReadsR ((PLift) false).proj
      (cellPDDΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := (cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw false).trans
      (cellPDDE_false_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hg := M.leftSide.hostComm₂_cutPair (M.leftPDD d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
    pLv (M.outerFamily.sort_slotAt true r₀) (cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false)
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_tensor_tensor_unit (PadL).left_cancel (PadL).right_cancel
        ((Pre).toShores.extPadding_tensor_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) hg
          (pairCut_reads O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
            (hostc).krange (hostc).hpA _))),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_tensor_tensor_unit (PadL).left_cancel (PadL).right_cancel
        ((Pre).toShores.extPadding_tensor_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D false)).base)
          ((passc) (rlc (.D false)).base) false (hostc).k (hostc).kiso (hostc).krange (hostc).hpA (hsdc) hg
          (pairCut_readsR O.res hV hp M.DL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) _ (hostc).kiso
            (hostc).krange (hostc).hpA _)))⟩

/-! ### The mirror probe -/

/-- **The total-zero pair of the mirror probe on the square of the probe is the descent of the cut of its `P_DD`** on
the two letters of the probe, read through the right unitor of the second letter. -/
theorem cellPDDE_true_eq :
    cellPDDE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true =
      ((Pre).toShores.inlProbe true (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe true (PRC))).hom) ≫
        (InducedCategory.homMk (((Pre).toShores.sh true).S.X.descend₂ (((Pre).toShores.sh true).S.X.letters₂
          (pairCut O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) (hostR).k
            (M.rightPDD d).hom))) :
          (Pre).toShores.inlProbe true (PRC) ⊗ (Pre).toShores.inlProbe true (PRC) ⟶
            (Pre).toShores.inlProbe true (PRC) ⊗ (Pre).toShores.inlProbe true (PRC)) ≫
        ((Pre).toShores.inlProbe true (PRC) ◁ (ρ_ ((Pre).toShores.inlProbe true (PRC))).inv) :=
  (Pre).toShores.inlHom_pairPower true _

/-- **The total-zero pair of the mirror fine strand as a coordinate projection** of the padded coordinates of `P²`. -/
abbrev cellPDDΦR : (PadR).toPaddingData.Xo ⊗ ((PadR).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) ⟶
    (PadR).toPaddingData.Xo ⊗ ((PadR).toPaddingData.Xo ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  rightUnitorConj (Coord.ofMat (X := (PadR).toPaddingData.Xo ⊗ (PadR).toPaddingData.Xo)
    (Y := (PadR).toPaddingData.Xo ⊗ (PadR).toPaddingData.Xo) (M.rightPDD d).P)

/-- **Both presentations of `P²` read the projection of the total-zero lift of the mirror probe as its total-zero
pair** (Lemma 15.16). -/
theorem cellPDDLift_reads_true :
    (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) ((PLift) true).n).ReadsL ((PLift) true).proj
      (cellPDDΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) ∧
    (Detectors.PaddingPresentations.power ((ExtC).side true) (PadR) ((PLift) true).n).ReadsR ((PLift) true).proj
      (cellPDDΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) := by
  have e := (cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw true).trans
      (cellPDDE_true_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hg := M.rightSide.hostComm₂_cutPair (M.rightPDD d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1
    pRv (M.outerFamily.sort_slotAt false l₀) (cellPDDMat_natural M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true)
  exact ⟨Detectors.PaddingPresentations.readsL_congr e
      (Detectors.PaddingPresentations.readsL_tensor_tensor_unit (PadR).left_cancel (PadR).right_cancel
        ((Pre).toShores.extPadding_tensor_readsL O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) hg
          (pairCut_reads O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
            (hostR).krange (hostR).hpA _))),
    Detectors.PaddingPresentations.readsR_congr e
      (Detectors.PaddingPresentations.readsR_tensor_tensor_unit (PadR).left_cancel (PadR).right_cancel
        ((Pre).toShores.extPadding_tensor_readsR O.res hV hp (actc) (Fine.wordCar (Pc) (rlc (.D true)).base)
          ((passc) (rlc (.D true)).base) true (hostR).k (hostR).kiso (hostR).krange (hostR).hpA (hsdR) hg
          (pairCut_readsR O.res hV hp M.DR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) _ (hostR).kiso
            (hostR).krange (hostR).hpA _)))⟩

end SymPlGH.Evaluation.Odd.Record
