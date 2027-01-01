module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The corner values of the passages of the vacuum lifts as carrier maps (Lemma 15.16, the padding; Section 15)

Lemma 15.16 (the padding), Lemma 15.17 and Section 15.

* `cellVacCut_readsMix_x_c`: **the corner value of the passage of a vacuum lift through a probe is read by the
  presentations of the matching corners of the cuts as a reindexed carrier map `T`**, when it is carried by the corner
  cut maps (the first power through the right unitor) and the comparisons to the opening of `T`.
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
  RNatCell.Notation.hostc RNatCell.Notation.hostR RNatCell.Notation.CJ RNatCell.Notation.PsJ RNatCell.Notation.KJ
  RNatCell.Notation.PsJJ
variable (A : Bool → BimCat (cornerRefFrobenius hV))
  (a : ∀ b, A b ⟶ SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) ((DW) b))
  (ha : ∀ b, a b ≫ BimCat.bimMonoidalDagger.adjoint (a b) = 𝟙 (A b))
  (habs : ∀ b, (BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Shc).read (Sum.inr (LetM)) =
    𝟙 _)

open scoped RNatCell.Notation.PsJJc RNatCell.Notation.PsJcJJ Notation.YJ_LCut_etc Notation.UFixC Notation.ULawC
set_option hygiene false in
local notation "PcJ" x:max c:max => cellPassJc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw x c
set_option hygiene false in
local notation "ψJ" b:max => cellPsiJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw
    A a b
set_option hygiene false in
local notation "PCJ" b:max => presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
    hl₀ r₀ hr₀ hw
    A a b
open scoped Notation.VLj

set_option hygiene false in
local notation "VCut" x:max c:max => cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots l₀ hl₀ r₀ hr₀ hw (side := id) (VLj)
  (cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellVacLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer) A a x c

/-- The passing of a cut carrier followed by another. -/
abbrev cellPassJc (x c : Bool) :=
  passesCarrier_tensor O.res hV hp ((CJ) x) ((CJ) c) ((PsJ) x) ((PsJ) c)

/-- **The corner value of the passage of the vacuum lift of the left probe through the left probe, as a carrier
map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellVacCut_readsMix_false_false
    {T : Matrix ((YJ false) × (PJ false).Xo.ι) ((PJ false).Xo.ι × (YJ false)) ℂ}
    (hT : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) false)) T)
    (hg : (VCut false false) ≫ (ψJ false ⊗ₘ ((ρ_ (A false)).hom ≫ ψJ false)) ≫
        (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false)
          ((PcJ false false))).hom =
      (((ρ_ (A false)).hom ≫ ψJ false) ⊗ₘ ψJ false) ≫
        (carrierTensorIso O.res ((CJ) false) ((CJ) false) hV hp ((PsJ) false) ((PsJ) false)
          ((PcJ false false))).hom ≫
        carrierHom O.res hV hp hT ((PcJ false false)) ((PcJ false false))) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side false) (PJ false) (PCJ false) ((VLj) false).n)
      (PCJ false) (VCut false false)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ false)) (Equiv.prodPUnit (PJ false).Xo.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit (PJ false).Xo.ι).symm (Equiv.refl (YJ false))).symm) :=
  readsMix_presPow_one O.res hV hp ((ExtC).side false) (PJ false) ((CJ) false) ((PsJ) false) (ψJ false)
    (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a)
        (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw
      A a false) ((CJ) false) ((PsJ) false)
    (ψJ false) (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw A a) ((PcJ false false)) ((PcJ false false)) hT hg

/-- **The corner value of the passage of the vacuum lift of the left probe through the mirror probe, as a carrier
map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellVacCut_readsMix_false_true
    {T : Matrix ((YJ true) × (PJ false).Xo.ι) ((PJ false).Xo.ι × (YJ true)) ℂ}
    (hT : CodeFamily.Carrier.Hom (((CJ) false).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) false)) T)
    (hg : (VCut false true) ≫ (ψJ true ⊗ₘ ((ρ_ (A false)).hom ≫ ψJ false)) ≫
        (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
          ((PcJ true false))).hom =
      (((ρ_ (A false)).hom ≫ ψJ false) ⊗ₘ ψJ true) ≫
        (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
          ((PcJ false true))).hom ≫
        carrierHom O.res hV hp hT ((PcJ false true)) ((PcJ true false))) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side false) (PJ false) (PCJ false) ((VLj) false).n)
      (PCJ true) (VCut false true)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ true)) (Equiv.prodPUnit (PJ false).Xo.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit (PJ false).Xo.ι).symm (Equiv.refl (YJ true))).symm) :=
  readsMix_presPow_one O.res hV hp ((ExtC).side false) (PJ false) ((CJ) false) ((PsJ) false) (ψJ false)
    (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a)
        (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw
      A a false) ((CJ) true) ((PsJ) true)
    (ψJ true) (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw A a) ((PcJ false true)) ((PcJ true false)) hT hg

/-- **The corner value of the passage of the vacuum lift of the mirror probe through the left probe, as a carrier
map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellVacCut_readsMix_true_false
    {T : Matrix ((YJ false) × (PJ true).Xo.ι) ((PJ true).Xo.ι × (YJ false)) ℂ}
    (hT : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) false)) (((CJ) false).tensor ((CJ) true)) T)
    (hg : (VCut true false) ≫ (ψJ false ⊗ₘ ((ρ_ (A true)).hom ≫ ψJ true)) ≫
        (carrierTensorIso O.res ((CJ) false) ((CJ) true) hV hp ((PsJ) false) ((PsJ) true)
          ((PcJ false true))).hom =
      (((ρ_ (A true)).hom ≫ ψJ true) ⊗ₘ ψJ false) ≫
        (carrierTensorIso O.res ((CJ) true) ((CJ) false) hV hp ((PsJ) true) ((PsJ) false)
          ((PcJ true false))).hom ≫
        carrierHom O.res hV hp hT ((PcJ true false)) ((PcJ false true))) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side true) (PJ true) (PCJ true) ((VLj) true).n)
      (PCJ false) (VCut true false)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ false)) (Equiv.prodPUnit (PJ true).Xo.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit (PJ true).Xo.ι).symm (Equiv.refl (YJ false))).symm) :=
  readsMix_presPow_one O.res hV hp ((ExtC).side true) (PJ true) ((CJ) true) ((PsJ) true) (ψJ true)
    (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a)
        (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw
      A a true) ((CJ) false) ((PsJ) false)
    (ψJ false) (presCornerJ_eq_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw A a) ((PcJ true false)) ((PcJ false true)) hT hg

/-- **The corner value of the passage of the vacuum lift of the mirror probe through the mirror probe, as a carrier
map, is read by the presentations of the matching corners of the cuts.** -/
theorem cellVacCut_readsMix_true_true
    {T : Matrix ((YJ true) × (PJ true).Xo.ι) ((PJ true).Xo.ι × (YJ true)) ℂ}
    (hT : CodeFamily.Carrier.Hom (((CJ) true).tensor ((CJ) true)) (((CJ) true).tensor ((CJ) true)) T)
    (hg : (VCut true true) ≫ (ψJ true ⊗ₘ ((ρ_ (A true)).hom ≫ ψJ true)) ≫
        (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true)
          ((PcJ true true))).hom =
      (((ρ_ (A true)).hom ≫ ψJ true) ⊗ₘ ψJ true) ≫
        (carrierTensorIso O.res ((CJ) true) ((CJ) true) hV hp ((PsJ) true) ((PsJ) true)
          ((PcJ true true))).hom ≫
        carrierHom O.res hV hp hT ((PcJ true true)) ((PcJ true true))) :
    ReadsMix O.res hV
      (presPow O.res hV ((ExtC).side true) (PJ true) (PCJ true) ((VLj) true).n)
      (PCJ true) (VCut true true)
      (Coord.permMatrix (Equiv.prodCongr (Equiv.refl (YJ true)) (Equiv.prodPUnit (PJ true).Xo.ι).symm) * T *
        Coord.permMatrix (Equiv.prodCongr (Equiv.prodPUnit (PJ true).Xo.ι).symm (Equiv.refl (YJ true))).symm) :=
  readsMix_presPow_one O.res hV hp ((ExtC).side true) (PJ true) ((CJ) true) ((PsJ) true) (ψJ true)
    (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw A a)
        (naturalPres_presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
            hw
      A a true) ((CJ) true) ((PsJ) true)
    (ψJ true) (presCornerJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
        hr₀ hw A a) ((PcJ true true)) ((PcJ true true)) hT hg

end SymPlGH.Evaluation.Odd.Record
