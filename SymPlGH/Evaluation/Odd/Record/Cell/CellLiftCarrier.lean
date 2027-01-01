module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassReads
public import SymPlGH.Evaluation.Odd.Fine.PresentedCarriers
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The corner values of the passages of the lifts as carrier maps (Lemma 15.16)

Lemma 15.16 (the corner value of the passage of a lift),
Lemma 15.17.

At the cell of the last pair of slots, for the two probes with their cut carriers `cellCarJ b` (the carrier of the base
word of the range of the cut letter), cut maps `cellKJ b` and the cut map `cellPowCut b` of the square of the probe:

* `presCutJ_eq`: the presentations of the cuts are the presentations through the cut maps;
* `cellLiftCut_readsMix`: **the gauge compression of the passage of a total-zero lift through a probe is read by the
  presentations of the cuts as a reindexed carrier map `T`**, when it is carried by the cut maps and the comparisons
  to the opening of `T` (the carrier form of the corner value of Lemma 15.16).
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

open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.UReal_cellJ Notation.Real_cellJ Notation.Retr
  Notation.URet Notation.Hut_cellJ Notation.PLift Notation.PFam Notation.Co Notation.CrossE Notation.muC Notation.etaC
  Notation.Incl_cellJ Notation.Law Notation.Symm Notation.Pre Notation.LetM Notation.PJ Notation.LetH RNatCell.Notation.DW
  RNatCell.Notation.uW RNatCell.Notation.χW Notation.rlc RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.hostc RNatCell.Notation.hostR

/-- The carrier of the cut letter of each probe of the cell. -/
abbrev cellCarJ (b : Bool) := Fine.wordCar (Pc) (rlc (.D b)).base

/-- Its passing of the corner. -/
abbrev cellPassJ (b : Bool) := (passc) (rlc (.D b)).base

open scoped RNatCell.Notation.CJ RNatCell.Notation.PsJ

/-- **The cut map of each probe of the cell** into the opening of its carrier. -/
def cellKJ : ∀ b : Bool, SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) ((DW) b) ⟶
    FO O.res hV hp ((CJ) b) ((PsJ) b)
  | false => (hostc).k
  | true => (hostR).k

open scoped RNatCell.Notation.KJ

/-- The passing of the square carrier of a probe. -/
abbrev cellPassJJ (b : Bool) := passesCarrier_tensor O.res hV hp ((CJ) b) ((CJ) b) ((PsJ) b) ((PsJ) b)

open scoped RNatCell.Notation.PsJJ

/-- The passing of the square carrier of a probe followed by a cut carrier. -/
abbrev cellPassJJc (b c : Bool) :=
  passesCarrier_tensor O.res hV hp (((CJ) b).tensor ((CJ) b)) ((CJ) c) ((PsJJ) b) ((PsJ) c)

/-- The passing of a cut carrier followed by the square carrier of a probe. -/
abbrev cellPassJcJJ (b c : Bool) :=
  passesCarrier_tensor O.res hV hp ((CJ) c) (((CJ) b).tensor ((CJ) b)) ((PsJ) c) ((PsJJ) b)

variable (A : Bool → BimCat (cornerRefFrobenius hV))
  (a : ∀ b, A b ⟶ SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) ((DW) b))
  (ha : ∀ b, a b ≫ BimCat.bimMonoidalDagger.adjoint (a b) = 𝟙 (A b))
  (habs : ∀ b, (BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Shc).read (Sum.inr (LetM)) =
    𝟙 _)

/-- **The cut map of the matching corner of each probe** into the opening of its carrier. -/
abbrev cellPsiJ (b : Bool) : A b ⟶ FO O.res hV hp ((CJ) b) ((PsJ) b) := a b ≫ (KJ) b

open scoped RNatCell.Notation.PsJJc RNatCell.Notation.PsJcJJ

/-- The corner presentation of the left lift. -/
theorem presCornerJ_eq_false (Z : BimCat (cornerRefFrobenius hV)) :
    presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false Z =
      presentCut O.res hV hp ((CJ) false) Z ((PsJ) false) (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false) :=
  (presentCut_comp O.res hV hp ((CJ) false) ((PsJ) false) (a false) ((KJ) false) Z).symm

/-- **The cut map of the square of the left probe**: `k ⊗ ρ k`, then the comparison
`F(P) ⊗ F(P) ≅ F(P ⊗ P)`. -/
abbrev cellPowCutFalse :=
  squareCut O.res hV hp ((ExtC).side false) (PJ false) ((CJ) false) ((PsJ) false) (cellPsiJ M xfer O hV hp pDL pAR pL1
    pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false) ((PsJJ) false)

/-- The corner presentation of the right lift. -/
theorem presCornerJ_eq_true (Z : BimCat (cornerRefFrobenius hV)) :
    presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true Z =
      presentCut O.res hV hp ((CJ) true) Z ((PsJ) true) (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true) :=
  (presentCut_comp O.res hV hp ((CJ) true) ((PsJ) true) (a true) ((KJ) true) Z).symm

/-- **The cut map of the square of the mirror probe**: `k ⊗ ρ k`, then the comparison
`F(P) ⊗ F(P) ≅ F(P ⊗ P)`. -/
abbrev cellPowCutTrue :=
  squareCut O.res hV hp ((ExtC).side true) (PJ true) ((CJ) true) ((PsJ) true) (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv
    pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true) ((PsJJ) true)

open scoped Notation.YJ_LCut_etc Notation.UFixC Notation.ULawC

/-- **The corner value of the passage of the total-zero lift of the left probe through the left probe, as
a carrier map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellLiftCut_readsMix_false_false
    {T : Matrix ((YJ false) × ((PJ false).Xo.ι × (PJ false).Xo.ι)) (((PJ false).Xo.ι × (PJ false).Xo.ι) × (YJ false)) ℂ}
    (hT : CodeFamily.Carrier.Hom ((((CJ) false).tensor ((CJ) false)).tensor ((CJ) false))
      (((CJ) false).tensor (((CJ) false).tensor ((CJ) false))) T)
    (hg : (LCut false false) ≫ (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a false ⊗ₘ (PowCut_false)) ≫
        (carrierTensorIso O.res ((CJ) false) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) false) ((PsJJ) false)
          ((PsJcJJ) false false)).hom =
      ((PowCut_false) ⊗ₘ cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw A a false) ≫
        (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) false) hV hp ((PsJJ) false) ((PsJ) false)
          ((PsJJc) false false)).hom ≫
        carrierHom O.res hV hp hT ((PsJJc) false false) ((PsJcJJ) false false)) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side false) (PJ false) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false) ((PLift) false).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
        (LCut false false)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ false))
          (Equiv.prodCongr (Equiv.refl (PJ false).Xo.ι) (Equiv.prodPUnit (PJ false).Xo.ι).symm)) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (PJ false).Xo.ι)
          (Equiv.prodPUnit (PJ false).Xo.ι).symm) (Equiv.refl (YJ false))).symm) :=
  readsMix_presPow_two O.res hV hp ((ExtC).side false) (PJ false) ((CJ) false) ((PsJ) false) (cellPsiJ M xfer O hV hp
    pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
    ((PsJJ) false) (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a) (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw A a false) ((CJ) false) ((PsJ) false)
    (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
      (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
      a) ((PsJJc) false false) ((PsJcJJ) false false) hT hg

/-- **The corner value of the passage of the total-zero lift of the left probe through the mirror probe, as
a carrier map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellLiftCut_readsMix_false_true
    {T : Matrix ((YJ true) × ((PJ false).Xo.ι × (PJ false).Xo.ι)) (((PJ false).Xo.ι × (PJ false).Xo.ι) × (YJ true)) ℂ}
    (hT : CodeFamily.Carrier.Hom ((((CJ) false).tensor ((CJ) false)).tensor ((CJ) true))
      (((CJ) true).tensor (((CJ) false).tensor ((CJ) false))) T)
    (hg : (LCut false true) ≫ (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a true ⊗ₘ (PowCut_false)) ≫
        (carrierTensorIso O.res ((CJ) true) (((CJ) false).tensor ((CJ) false)) hV hp ((PsJ) true) ((PsJJ) false)
          ((PsJcJJ) false true)).hom =
      ((PowCut_false) ⊗ₘ cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw A a true) ≫
        (carrierTensorIso O.res (((CJ) false).tensor ((CJ) false)) ((CJ) true) hV hp ((PsJJ) false) ((PsJ) true)
          ((PsJJc) false true)).hom ≫
        carrierHom O.res hV hp hT ((PsJJc) false true) ((PsJcJJ) false true)) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side false) (PJ false) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false) ((PLift) false).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
        (LCut false true)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ true))
          (Equiv.prodCongr (Equiv.refl (PJ false).Xo.ι) (Equiv.prodPUnit (PJ false).Xo.ι).symm)) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (PJ false).Xo.ι)
          (Equiv.prodPUnit (PJ false).Xo.ι).symm) (Equiv.refl (YJ true))).symm) :=
  readsMix_presPow_two O.res hV hp ((ExtC).side false) (PJ false) ((CJ) false) ((PsJ) false) (cellPsiJ M xfer O hV hp
    pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
    ((PsJJ) false) (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a) (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw A a false) ((CJ) true) ((PsJ) true)
    (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
      (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
      a) ((PsJJc) false true) ((PsJcJJ) false true) hT hg

/-- **The corner value of the passage of the total-zero lift of the mirror probe through the left probe, as
a carrier map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellLiftCut_readsMix_true_false
    {T : Matrix ((YJ false) × ((PJ true).Xo.ι × (PJ true).Xo.ι)) (((PJ true).Xo.ι × (PJ true).Xo.ι) × (YJ false)) ℂ}
    (hT : CodeFamily.Carrier.Hom ((((CJ) true).tensor ((CJ) true)).tensor ((CJ) false))
      (((CJ) false).tensor (((CJ) true).tensor ((CJ) true))) T)
    (hg : (LCut true false) ≫ (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a false ⊗ₘ (PowCut_true)) ≫
        (carrierTensorIso O.res ((CJ) false) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) false) ((PsJJ) true)
          ((PsJcJJ) true false)).hom =
      ((PowCut_true) ⊗ₘ cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw A a false) ≫
        (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) false) hV hp ((PsJJ) true) ((PsJ) false)
          ((PsJJc) true false)).hom ≫
        carrierHom O.res hV hp hT ((PsJJc) true false) ((PsJcJJ) true false)) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side true) (PJ true) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true) ((PLift) true).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
        (LCut true false)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ false))
          (Equiv.prodCongr (Equiv.refl (PJ true).Xo.ι) (Equiv.prodPUnit (PJ true).Xo.ι).symm)) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (PJ true).Xo.ι)
          (Equiv.prodPUnit (PJ true).Xo.ι).symm) (Equiv.refl (YJ false))).symm) :=
  readsMix_presPow_two O.res hV hp ((ExtC).side true) (PJ true) ((CJ) true) ((PsJ) true) (cellPsiJ M xfer O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
    ((PsJJ) true) (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a) (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw A a true) ((CJ) false) ((PsJ) false)
    (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a false)
      (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
      a) ((PsJJc) true false) ((PsJcJJ) true false) hT hg

/-- **The corner value of the passage of the total-zero lift of the mirror probe through the mirror probe, as
a carrier map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellLiftCut_readsMix_true_true
    {T : Matrix ((YJ true) × ((PJ true).Xo.ι × (PJ true).Xo.ι)) (((PJ true).Xo.ι × (PJ true).Xo.ι) × (YJ true)) ℂ}
    (hT : CodeFamily.Carrier.Hom ((((CJ) true).tensor ((CJ) true)).tensor ((CJ) true))
      (((CJ) true).tensor (((CJ) true).tensor ((CJ) true))) T)
    (hg : (LCut true true) ≫ (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a true ⊗ₘ (PowCut_true)) ≫
        (carrierTensorIso O.res ((CJ) true) (((CJ) true).tensor ((CJ) true)) hV hp ((PsJ) true) ((PsJJ) true)
          ((PsJcJJ) true true)).hom =
      ((PowCut_true) ⊗ₘ cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw A a true) ≫
        (carrierTensorIso O.res (((CJ) true).tensor ((CJ) true)) ((CJ) true) hV hp ((PsJJ) true) ((PsJ) true)
          ((PsJJc) true true)).hom ≫
        carrierHom O.res hV hp hT ((PsJJc) true true) ((PsJcJJ) true true)) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side true) (PJ true) (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true) ((PLift) true).n)
      (presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
        (LCut true true)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ true))
          (Equiv.prodCongr (Equiv.refl (PJ true).Xo.ι) (Equiv.prodPUnit (PJ true).Xo.ι).symm)) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (PJ true).Xo.ι)
          (Equiv.prodPUnit (PJ true).Xo.ι).symm) (Equiv.refl (YJ true))).symm) :=
  readsMix_presPow_two O.res hV hp ((ExtC).side true) (PJ true) ((CJ) true) ((PsJ) true) (cellPsiJ M xfer O hV hp pDL
    pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
    ((PsJJ) true) (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
      r₀ hr₀ hw A a) (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      l₀ hl₀ r₀ hr₀ hw A a true) ((CJ) true) ((PsJ) true)
    (cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a true)
      (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A
      a) ((PsJJc) true true) ((PsJcJJ) true true) hT hg

end SymPlGH.Evaluation.Odd.Record
