module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerCarrier
public import SymPlGH.Evaluation.Odd.Structure.ShoreCornerNative
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The own corner values of the lifts at the cell through the native self-exchanges (Section 15)

See Section 15. The carrier maps of `cellLiftCut_hg_b_b` and `cellVacCut_hg_b_b` are cuts of the self-exchanges of
the S-hosts; on the total-zero and vacuum ranges they are the cuts of the native self-exchanges of the fine code data
(conjugated at the mirror shore: the self-exchange of the conjugated mirror datum):

* `cellTNat_false`, `cellTNat_true`, `cellVNat_false`, `cellVNat_true`: the cuts of the native self-exchanges as natural
  maps of the cut carriers;
* `cellLiftCut_hgNat_false_false`, `cellLiftCut_hgNat_true_true`, `cellVacCut_hgNat_false_false`,
  `cellVacCut_hgNat_true_true`: **the own corner values are carried by the cut maps to the openings of the cuts of the
  native self-exchanges**.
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
  RNatCell.Notation.jL RNatCell.Notation.jR Notation.PLift RNatCell.Notation.CJ RNatCell.Notation.PsJ
  RNatCell.Notation.PsJJ Notation.PiC Notation.ExtC RNatCell.Notation.uW RNatCell.Notation.IncC Notation.UFixC
  Notation.ULawC Notation.LCut Notation.LPow RNatCell.Notation.IPow RNatCell.Notation.PsJJc RNatCell.Notation.PsJcJJ
  Notation.VLj Notation.VFix Notation.VLaw Notation.PiV Notation.VCut Notation.VPow RNatCell.Notation.HostW

/-- The cut by `P_DD` of the cable of the native self-exchange of the left strand, natural for the codes. -/
theorem cellTNat_false : CodeFamily.Carrier.Hom ((((CJ) false).tensor ((CJ) false)).tensor ((CJ) false))
    (((CJ) false).tensor (((CJ) false).tensor ((CJ) false))) (cornerPairMat (d.exch false false) (M.leftPDD d).P) :=
  carrierHom_of_eq (cornerPairMat_hom
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (M.cornerPair_native_left d)

/-- The cut by `P̄_DD` of the cable of the conjugate native self-exchange of the mirror strand, natural for the codes.
-/
theorem cellTNat_true : CodeFamily.Carrier.Hom ((((CJ) true).tensor ((CJ) true)).tensor ((CJ) true))
    (((CJ) true).tensor (((CJ) true).tensor ((CJ) true)))
    (cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P) :=
  carrierHom_of_eq (cornerPairMat_hom
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (M.cornerPair_native_right d)

/-- The cut by the vacuum of the native self-exchange of the left strand, natural for the codes. -/
theorem cellVNat_false : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) false))
    (cornerOneMat (d.exch false false) (d.vacuumProj false)) :=
  carrierHom_of_eq (cornerOneMat_hom
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellVhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (M.cornerOne_native_left d)

/-- The cut by the vacuum of the conjugate native self-exchange of the mirror strand, natural for the codes. -/
theorem cellVNat_true : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) true))
    (cornerOneMat ((d.exch true true).map star) (d.vacuumProj true)) :=
  carrierHom_of_eq (cornerOneMat_hom
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellVhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (M.cornerOne_native_right d)

set_option maxHeartbeats 1270000 in
/-- **The corner value of the passage of the total-zero lift of the left probe through its own probe is carried by the
cut maps to the opening of the cut of the native self-exchange** (Lemma 15.16). -/
theorem cellLiftCut_hgNat_false_false :
    (LCut false false) ≫ ((PsiC) false ⊗ₘ cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) false) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) false) ((PsJJ) false)
        ((PsJcJJ) false false)).hom =
    (cellPowCutFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) false) hV hp ((PsJJ) false) ((PsJ) false)
        ((PsJJc) false false)).hom ≫
      carrierHom O.res hV hp (cellTNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
        l₀ hl₀ r₀
        hr₀ hw) ((PsJJc) false false) ((PsJcJJ) false false) := by
  rw [← carrierHom_congr O.res hV hp (cornerPairMat_hom
    (cellRhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellQhomFalse M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (cellTNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (M.cornerPair_native_left d) ((PsJJc) false false) ((PsJcJJ) false false)]
  exact cellLiftCut_hg_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz

set_option maxHeartbeats 1270000 in
/-- **The corner value of the passage of the total-zero lift of the mirror probe through its own probe is carried by the
cut maps to the opening of the cut of the native self-exchange** (Lemma 15.16). -/
theorem cellLiftCut_hgNat_true_true :
    (LCut true true) ≫ ((PsiC) true ⊗ₘ cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots l₀ hl₀ r₀ hr₀ hw (AC) (IncD)) ≫
      (carrierTensorIso O.res ((CJ) true) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) true) ((PsJJ) true)
        ((PsJcJJ) true true)).hom =
    (cellPowCutTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw (AC)
        (IncD) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) true) hV hp ((PsJJ) true) ((PsJ) true)
        ((PsJJc) true true)).hom ≫
      carrierHom O.res hV hp (cellTNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
        l₀ hl₀ r₀
        hr₀ hw) ((PsJJc) true true) ((PsJcJJ) true true) := by
  rw [← carrierHom_congr O.res hV hp (cornerPairMat_hom
    (cellRhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellQhomTrue M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (cellTNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (M.cornerPair_native_right d) ((PsJJc) true true) ((PsJcJJ) true true)]
  exact cellLiftCut_hg_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz

/-- **The corner value of the passage of the vacuum lift of the left probe through its own probe is carried by the cut
maps to the opening of the cut of the native self-exchange** (Lemma 15.16). -/
theorem cellVacCut_hgNat_false_false :
    (VCut false false) ≫ ((PsiC) false ⊗ₘ ((ρ_ ((AC) false)).hom ≫ (PsiC) false)) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false) ((PsJJ) false)).hom =
    (((ρ_ ((AC) false)).hom ≫ (PsiC) false) ⊗ₘ (PsiC) false) ≫
      (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false) ((PsJJ) false)).hom ≫
      carrierHom O.res hV hp (cellVNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
        l₀ hl₀ r₀
        hr₀ hw) ((PsJJ) false) ((PsJJ) false) := by
  refine (cellVacCut_hg_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv
    lxfer hVe hpe hVz).trans ?_
  refine congrArg (fun f => _ ≫ _ ≫ f) ?_
  exact carrierHom_congr O.res hV hp _ _ (M.cornerOne_native_left d) _ _

/-- **The corner value of the passage of the vacuum lift of the mirror probe through its own probe is carried by the cut
maps to the opening of the cut of the native self-exchange** (Lemma 15.16). -/
theorem cellVacCut_hgNat_true_true :
    (VCut true true) ≫ ((PsiC) true ⊗ₘ ((ρ_ ((AC) true)).hom ≫ (PsiC) true)) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true) ((PsJJ) true)).hom =
    (((ρ_ ((AC) true)).hom ≫ (PsiC) true) ⊗ₘ (PsiC) true) ≫
      (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true) ((PsJJ) true)).hom ≫
      carrierHom O.res hV hp (cellVNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
        l₀ hl₀ r₀
        hr₀ hw) ((PsJJ) true) ((PsJJ) true) := by
  refine (cellVacCut_hg_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv
    lxfer hVe hpe hVz).trans ?_
  refine congrArg (fun f => _ ≫ _ ≫ f) ?_
  exact carrierHom_congr O.res hV hp _ _ (M.cornerOne_native_right d) _ _

end SymPlGH.Evaluation.Odd.Record
