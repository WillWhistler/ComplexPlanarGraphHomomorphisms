module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerNative
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCarrier
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeProduct
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadJReads
public import SymPlGH.Evaluation.Odd.Fine.CodeSelfAbsorb
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftCrossPassive
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product of each probe code absorbs the self-crossing of its total-zero lift (Lemma 15.17)

Lemmas 15.16 and 15.17.

At an outer opening whose last two slots carry the cell, for the total-zero lift `R` of each probe (`P_DD`, conjugated
at the mirror shore), with `j : R → P ⊗ P` its inclusion into the square, the code projection `e = j E j^*` and the
product of the code `m = (j ⊗ j) μ_E j^*` (`cellGradeE`, `cellGradeMul`):

* `cellSelfLetter_reads_false`, `_true`: **the passage of the lift through its own probe is read at the matching cut**
  as the cut by `P_DD` of the cable over the pair of the native self-exchange, conjugated by the coordinate isometry
  of the lift into the square (the corner value of `cellLiftCut_hgNat_b_b` through `cellLiftCut_readsMix_b_b` and
  `cellJLetter_reads_b`);
* `cellSelfCross_reads_false`, `_true`: **the self-crossing of the lift is read** as the cable of that reading over the
  square of the probe (`Alpha.liftCross_eq_passive`, `passive_cable_eq`);
* `cellLiftIncl_reads_b`, `cellGradeE_readsJ_b`, `cellGradeComp_readsJ_b`: the inclusion, the code projection and the
  pair product read at the matching cut;
* `cellCodeCable_copy_b`: the compression of the cable to the atom chart is the self-crossing of the fine code, fixed
  by the COPY product (`FineCodeData.copy_cross`, `copy_cross_star`, Lemma 15.16);
* `cellCodeSelfAbsorb_false`, `cellCodeSelfAbsorb_true`: **`(e ⊗ e) c_(R,R) m = (e ⊗ e) m`**, by the uniqueness of
  readings (`readsL₂_unique`) and `selfAbsorb_core_smul`.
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
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.LetM

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.LetH

without_info_trees
open scoped Notation.XoC

without_info_trees
open scoped Notation.PX

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.UFixA

without_info_trees
open scoped RNatCell.Notation.ULawA

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LetF" => ((PFam).letters false (.inr (.inl false)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XoF" => (PJ false).Xo

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JF" => (UF ≫ ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JdF" => (((PJ false).Xo ◁ (ρ_ (PJ false).Xo).inv) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UF)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PiF" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo ⊗ (PJ false).Xo)
  (Y := (PJ false).Xo ⊗ (PJ false).Xo) (M.leftPDD d).P

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KF" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ false).Xo ⊗ (PJ false).Xo) ⊗ (PJ false).Xo)
  (Y := (PJ false).Xo ⊗ ((PJ false).Xo ⊗ (PJ false).Xo)) (pairCableMat (d.exch false false))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CPF" => ((PiF ▷ (PJ false).Xo) ≫ KF ≫ ((PJ false).Xo ◁ PiF))

without_info_trees
open scoped RNatCell.Notation.GE

without_info_trees
open scoped RNatCell.Notation.GComp

without_info_trees
open scoped RNatCell.Notation.GMul

without_info_trees
open scoped RNatCell.Notation.At

without_info_trees
open scoped RNatCell.Notation.IMw

without_info_trees
open scoped RNatCell.Notation.IHw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RJ" => cellPadJ_restrictsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "jF" => (((PLift) false).incl ≫ (((ExtC).side false).probe.obj ◁ (ρ_ ((ExtC).side false).probe.obj).hom))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoF" => ((At) false).iso

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PXF2" => ((PX) false ⊗ₘ (PX) false)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoJ" => (IsoF ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXF2)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsodJ" => (PXF2 ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoF)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "MuJ" => (((Real.sqrt ((At) false).r : ℝ) : ℂ)⁻¹ •
  (SymPlGH.Evaluation.Frames.Coord.copyMul ((At) false).G ≫ IsoJ))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XI" => (XoC false).ι

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoP" => (IsoF : SymPlGH.Evaluation.Frames.Coord.of ((At) false).G ⟶ (PJ false).Xo ⊗ (PJ false).Xo)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PmF" => (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XI)
  (SymPlGH.Evaluation.Frames.Coord.of XI) (coordCopyCap XI) :
    ((PJ false).Xo ⊗ (PJ false).Xo) ⊗ ((PJ false).Xo ⊗ (PJ false).Xo) ⟶ (PJ false).Xo ⊗ (PJ false).Xo)

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.LPt

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "LetT" => ((PFam).letters true (.inr (.inl true)))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XoT" => (PJ true).Xo

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JT" => (UT ≫ ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JdT" => (((PJ true).Xo ◁ (ρ_ (PJ true).Xo).inv) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UT)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PiT" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ true).Xo ⊗ (PJ true).Xo)
  (Y := (PJ true).Xo ⊗ (PJ true).Xo) (M.rightPDD d).P

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KT" => SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ true).Xo ⊗ (PJ true).Xo) ⊗ (PJ true).Xo)
  (Y := (PJ true).Xo ⊗ ((PJ true).Xo ⊗ (PJ true).Xo)) (pairCableMat ((d.exch true true).map star))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CPT" => ((PiT ▷ (PJ true).Xo) ≫ KT ≫ ((PJ true).Xo ◁ PiT))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "jT" => (((PLift) true).incl ≫ (((ExtC).side true).probe.obj ◁ (ρ_ ((ExtC).side true).probe.obj).hom))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoT" => ((At) true).iso

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PXT2" => ((PX) true ⊗ₘ (PX) true)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoJT" => (IsoT ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXT2)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsodJT" => (PXT2 ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoT)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "MuJT" => (((Real.sqrt ((At) true).r : ℝ) : ℂ)⁻¹ •
  (SymPlGH.Evaluation.Frames.Coord.copyMul ((At) true).G ≫ IsoJT))

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "XIT" => (XoC true).ι

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "IsoPT" => (IsoT : SymPlGH.Evaluation.Frames.Coord.of ((At) true).G ⟶ (PJ true).Xo ⊗ (PJ true).Xo)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PmT" => (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XIT)
  (SymPlGH.Evaluation.Frames.Coord.of XIT) (coordCopyCap XIT) :
    ((PJ true).Xo ⊗ (PJ true).Xo) ⊗ ((PJ true).Xo ⊗ (PJ true).Xo) ⟶ (PJ true).Xo ⊗ (PJ true).Xo)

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


-- local notations at the cell
/-! ### The left probe -/

include h_vv lxfer hVe hpe hVz in
/-- **The passage of the total-zero lift of the left probe through its own probe is read** by the presentations of the
lift and of the probe as the cut by `P_DD` of the cable of the native self-exchange over the pair, conjugated by the
coordinate isometry of the lift (Lemma 15.16). -/
theorem cellSelfLetter_reads_false :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPf) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (LPf))
      (LetF).map ((JF ▷ XoF) ≫ CPF ≫ (XoF ◁ JdF)) := by
  have h := cellJLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer (AC) (IncD)
    (cellIncD_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    (cellIncD_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    false
    (cellLiftCut_readsMix_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD)
      (cellTNat_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftCut_hgNat_false_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  refine Detectors.PaddingPresentations.readsL₂_coord_congr h ?_
  have hC : SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ false).Xo ⊗ (PJ false).Xo) ⊗ (PJ false).Xo)
      (Y := (PJ false).Xo ⊗ ((PJ false).Xo ⊗ (PJ false).Xo)) (cornerPairMat (d.exch false false) (M.leftPDD d).P) =
      CPF := by
    ext1
    simp only [SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_ofMat,
      SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft, SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight,
      cornerPairMat, Matrix.mul_assoc]
  have e := ofMat_unitorConj₂ (PJ false).Xo (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)))
    ((cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (ReadWords.ShoreLetter.D false)).base) (cornerPairMat (d.exch false false) (M.leftPDD d).P)
  refine (congrArg (fun F => (UF ▷ (PJ false).Xo) ≫ F ≫
    ((PJ false).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UF)) e).trans ?_
  change (UF ▷ (PJ false).Xo) ≫ ((((PJ false).Xo ◁ (ρ_ (PJ false).Xo).hom) ▷ (PJ false).Xo) ≫
    SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ false).Xo ⊗ (PJ false).Xo) ⊗ (PJ false).Xo)
      (Y := (PJ false).Xo ⊗ ((PJ false).Xo ⊗ (PJ false).Xo)) (cornerPairMat (d.exch false false) (M.leftPDD d).P) ≫
    ((PJ false).Xo ◁ ((PJ false).Xo ◁ (ρ_ (PJ false).Xo).inv))) ≫
    ((PJ false).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UF) = _
  exact Detectors.unitorConj_whisker UF _ _ _ hC

/-- The coordinate isometry of the total-zero lift of the left probe into the square has range projection `P_DD`. -/
theorem cellJF_proj : JdF ≫ JF = PiF :=
  unitorConj_range UF PiF
    (cellLiftU_false_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- `P_DD` of the left probe is idempotent in the coordinates of its square. -/
theorem cellPiF_idem : PiF ≫ PiF = PiF := by
  ext1
  exact (d.totalZeroPair_idem false).eq

/-- The adjoint of the coordinate isometry of the lift into the square. -/
theorem cellJF_adjoint : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint JF = JdF :=
  adjoint_comp_unitor UF

/-- The reading of the chain word of the square of the left probe as its power is the identity. -/
theorem cellPowRead_false :
    Detectors.Alpha.powRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) (id false) ((PLift) false).n =
      𝟙 _ := by
  change (_ ◁ (_ ◁ 𝟙 _)) = _
  simp only [MonoidalCategory.whiskerLeft_id]
  rfl

set_option maxHeartbeats 3200000 in
include h_vv lxfer hVe hpe hVz in
/-- **The self-crossing of the total-zero lift of the left probe is read** by the presentations of the lift: the cable
over the square of the probe of the cut of the native self-exchange, conjugated by the coordinate isometry of the lift
into the square (Section 15). -/
theorem cellSelfCross_reads_false :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPf) (LPf))
      (Detectors.PaddingPresentations.tensor (LPf) (LPf))
      (Detectors.Alpha.liftCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (PLift) false false)
      ((JF ⊗ₘ JF) ≫ passCableMap (CPF) (CPF) ≫ (JdF ⊗ₘ JdF)) := by
  have hL := cellSelfLetter_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have hU := Detectors.PaddingPresentations.readsL₂_throughUnit (LPf) (PJ false).left_cancel (PJ false).right_cancel
  have hW := readsL₂_cable (LetF) ((LetF).cable (Passage.throughUnit _)) hL (readsL₂_cable (LetF) _ hL hU)
  have hi := readsL₂_restrict_incl (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2)
    ((PLift) false).incl ((PLift) false).incl_iso (UF)
    (cellLiftU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLiftHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLiftHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hg : Detectors.PaddingPresentations.ReadsL₂ (LPf)
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2)
      (Detectors.Alpha.liftPowRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) false) (UF) := by
    have e := cellPowRead_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw
    have e' : Detectors.Alpha.liftPowRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) false =
        ((PLift) false).incl := by
      unfold Detectors.Alpha.liftPowRead
      rw [e]
      exact Category.comp_id _
    exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (LPf)
      (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2) φ (UF)) e').mpr hi
  have h1 := Detectors.PaddingPresentations.readsL₂_whiskerLeft (LPf) hg
  have h3 := Detectors.PaddingPresentations.readsL₂_whiskerRight (LPf)
    (Detectors.PaddingPresentations.readsL₂_adjoint hg)
  rw [Detectors.Alpha.liftCross_eq_passive (Real) (Retr) (PLift) (URet) (UFixA) (Hut) (ULawA) false false]
  refine Detectors.PaddingPresentations.readsL₂_coord_congr
    (Detectors.PaddingPresentations.readsL₂_comp h1 (Detectors.PaddingPresentations.readsL₂_comp hW h3)) ?_
  exact Detectors.passive_cable_eq (UF) (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UF) (CPF)
    ((congrArg (fun x => (CPF) ≫ ((PJ false).Xo ◁ x))
      (cellJF_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)).trans
      (Detectors.cut_idem_whisker _ _
        (cellPiF_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)))

/-- **The inclusion of the total-zero lift of the left probe into the square of the probe is read** as the coordinate
isometry of the lift followed by the right unitor. -/
theorem cellLiftIncl_reads_false :
    Detectors.PaddingPresentations.ReadsL₂ (LPf)
      (Detectors.PaddingPresentations.tensor (PJ false) (PJ false)) (jF) (JF) :=
  Detectors.PaddingPresentations.readsL₂_comp
    (readsL₂_restrict_incl (Detectors.PaddingPresentations.power ((ExtC).side false) (PJ false) 2)
      ((PLift) false).incl ((PLift) false).incl_iso (UF)
      (cellLiftU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (Detectors.PaddingPresentations.readsL₂_whiskerLeft (PJ false)
      (Detectors.PaddingPresentations.readsL₂_rightUnitor (PJ false) (PJ false).left_cancel (PJ false).right_cancel))

/-- **The code projection of the left probe on its square is read at the matching cut** as the range projection of the
atom columns of its code. -/
theorem cellGradeE_readsJ_false :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (PJ false) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (PJ false)) ((GE) false)
      (((PX) false ⊗ₘ (PX) false) ≫ FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger IsoF ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) false ⊗ₘ (PX) false)) :=
    (Detectors.PaddingPresentations.readsL₂_of_restrictsL
      (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) false) ((RJ) false))
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) false) ((RJ) false))
      (cellGradeE_iso_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw d))

/-- **The pair product of the left probe is read at the matching cut** as the pair product of the coordinates. -/
theorem cellGradeComp_readsJ_false :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ false) (PJ false))
        (Detectors.PaddingPresentations.tensor (PJ false) (PJ false)))
      (Detectors.PaddingPresentations.tensor (PJ false) (PJ false)) ((GComp) false)
      ((((PX) false ⊗ₘ (PX) false) ⊗ₘ ((PX) false ⊗ₘ (PX) false)) ≫
        Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of (XoC false).ι)
          (SymPlGH.Evaluation.Frames.Coord.of (XoC false).ι) (coordCopyCap (XoC false).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) false ⊗ₘ (PX) false)) :=
    (Detectors.PaddingPresentations.readsL₂_of_restrictsL
      (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
      (Detectors.PaddingPresentations.restrictsL_tensor
        (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) false) ((RJ) false))
        (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) false) ((RJ) false)))
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) false) ((RJ) false))
      (cellGradeComp_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw))

/-- The reading of the code projection of the left probe at the matching cut is the range projection of the atom
columns, in the coordinates of the matching cut. -/
theorem cellGEJ_eq :
    (PXF2 ≫ FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger IsoF ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXF2) =
    (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP ≫ IsoP :
      (PJ false).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (PJ false).Xo) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix XI XI ℂ) ⊗ₖ (1 : Matrix XI XI ℂ))ᴴ *
      (SymPlGH.Evaluation.Frames.Coord.mat IsoF * (SymPlGH.Evaluation.Frames.Coord.mat IsoF)ᴴ) *
      ((1 : Matrix XI XI ℂ) ⊗ₖ (1 : Matrix XI XI ℂ)) =
    SymPlGH.Evaluation.Frames.Coord.mat IsoF * (SymPlGH.Evaluation.Frames.Coord.mat IsoF)ᴴ
  rw [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The reading of the pair product of the left probe at the matching cut is the pair product of the coordinates. -/
theorem cellCompJ_eq :
    ((((PX) false ⊗ₘ (PX) false) ⊗ₘ ((PX) false ⊗ₘ (PX) false)) ≫
      Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XI) (SymPlGH.Evaluation.Frames.Coord.of XI)
        (coordCopyCap XI) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXF2) = PmF := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix XI XI ℂ) ⊗ₖ (1 : Matrix XI XI ℂ))ᴴ *
      SymPlGH.Evaluation.Frames.Coord.mat (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XI)
        (SymPlGH.Evaluation.Frames.Coord.of XI) (coordCopyCap XI)) *
      (((1 : Matrix XI XI ℂ) ⊗ₖ (1 : Matrix XI XI ℂ)) ⊗ₖ ((1 : Matrix XI XI ℂ) ⊗ₖ (1 : Matrix XI XI ℂ))) =
    SymPlGH.Evaluation.Frames.Coord.mat (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XI)
        (SymPlGH.Evaluation.Frames.Coord.of XI) (coordCopyCap XI))
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The atom isometry of the code of the left probe is its atom chart. -/
theorem cellIsoF_mat :
    SymPlGH.Evaluation.Frames.Coord.mat IsoF = @id (Matrix (XI × XI) (Fin (d.s false)) ℂ) (d.B false) :=
  d.mat_uniformAtoms_iso false

/-- The atom isometry of the code of the left probe lies in the range of `P_DD`. -/
theorem cellIsoF_pdd : IsoP ≫ PiF = IsoP := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (@id (Matrix (XI × XI) (XI × XI) ℂ) (M.leftPDD d).P) * SymPlGH.Evaluation.Frames.Coord.mat IsoF =
    SymPlGH.Evaluation.Frames.Coord.mat IsoF
  rw [cellIsoF_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw]
  exact d.totalZeroPair_mul_B false

/-- The adjoint of the atom isometry of the code of the left probe is fixed by `P_DD`. -/
theorem cellIsoF_pdd_adjoint :
    PiF ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP =
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (SymPlGH.Evaluation.Frames.Coord.mat IsoF)ᴴ * (@id (Matrix (XI × XI) (XI × XI) ℂ) (M.leftPDD d).P) =
    (SymPlGH.Evaluation.Frames.Coord.mat IsoF)ᴴ
  rw [cellIsoF_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw]
  exact d.B_adjoint_mul_totalZeroPair false

/-- `P_DD` of the left probe passes the cable of its native self-exchange over the pair, in coordinates. -/
theorem cellKF_comm : (PiF ▷ (PJ false).Xo) ≫ KF = KF ≫ ((PJ false).Xo ◁ PiF) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (@id (Matrix (XI × (XI × XI)) ((XI × XI) × XI) ℂ) (pairCableMat (d.exch false false))) *
      ((@id (Matrix (XI × XI) (XI × XI) ℂ) (M.leftPDD d).P) ⊗ₖ (1 : Matrix XI XI ℂ)) =
    ((1 : Matrix XI XI ℂ) ⊗ₖ (@id (Matrix (XI × XI) (XI × XI) ℂ) (M.leftPDD d).P)) *
      (@id (Matrix (XI × (XI × XI)) ((XI × XI) × XI) ℂ) (pairCableMat (d.exch false false)))
  exact d.totalZeroPair_cable false false

/-- **The compressed self-crossing of the left code is absorbed by its COPY product** in the coordinates of the
matching cut (Lemma 15.16). -/
theorem cellCodeCable_copy_false :
    (IsoP ⊗ₘ IsoP) ≫ passCableMap (KF) (KF) ≫
      (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP ⊗ₘ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP) ≫
      SymPlGH.Evaluation.Frames.Coord.copyMul ((At) false).G ≫ IsoP =
    SymPlGH.Evaluation.Frames.Coord.copyMul ((At) false).G ≫ IsoP := by
  have key : ∀ B : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport false ×
      FineProbeLabel pair.rightSupport pair.leftSupport false) (Fin (d.s false)) ℂ, B = d.B false →
      (copyMatrix (Fin (d.s false)))ᴴ * ((B ⊗ₖ B)ᴴ * pairedCable (d.exch false false) * (B ⊗ₖ B)) =
        (copyMatrix (Fin (d.s false)))ᴴ := by
    intro B hB
    subst hB
    rw [← d.cross_eq_compress false false]
    exact d.copy_cross false
  exact coord_cable_copy' (PJ false).Xo ((At) false).G (d.exch false false) IsoP
    (key _ (cellIsoF_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

include h_vv lxfer hVe hpe hVz in
/-- **The product of the code of the left probe absorbs the self-crossing of its total-zero lift on the code range**
(Lemma 15.17): on the total-zero lift `R` of the left probe, with `j : R → P ⊗ P` its inclusion into the square of the
probe, `e = j E j^*` the code projection and `m = (j ⊗ j) μ_E j^*` the product of the code,
`(e ⊗ e) c_(R,R) m = (e ⊗ e) m`. Read at the matching cut, the self-crossing is the cable over the pair of the native
self-exchange cut by `P_DD`, which compresses to the self-crossing of the fine code (`FineCodeData.cross_eq_compress`),
fixed by its COPY product (Lemma 15.16, `FineCodeData.copy_cross`). -/
theorem cellCodeSelfAbsorb_false :
    ((jF ≫ (GE) false ≫ (EDagC).adjoint (jF)) ⊗ₘ (jF ≫ (GE) false ≫ (EDagC).adjoint (jF))) ≫
        Detectors.Alpha.liftCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (PLift) false false ≫
        (jF ⊗ₘ jF) ≫ (GMul) false ≫ (EDagC).adjoint (jF) =
      ((jF ≫ (GE) false ≫ (EDagC).adjoint (jF)) ⊗ₘ (jF ≫ (GE) false ≫ (EDagC).adjoint (jF))) ≫
        (jF ⊗ₘ jF) ≫ (GMul) false ≫ (EDagC).adjoint (jF) := by
  have hj := cellLiftIncl_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  have hjd := Detectors.PaddingPresentations.readsL₂_coord_congr (Detectors.PaddingPresentations.readsL₂_adjoint hj)
    (cellJF_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hGE := Detectors.PaddingPresentations.readsL₂_coord_congr
    (cellGradeE_readsJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellGEJ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hC := Detectors.PaddingPresentations.readsL₂_coord_congr
    (cellGradeComp_readsJ_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw)
    (cellCompJ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  have hX := cellSelfCross_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have hE := Detectors.PaddingPresentations.readsL₂_comp hj (Detectors.PaddingPresentations.readsL₂_comp hGE hjd)
  have hEE := Detectors.PaddingPresentations.readsL₂_tensor hE hE
  have hjj := Detectors.PaddingPresentations.readsL₂_tensor hj hj
  have hM := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hGE hGE)
    (Detectors.PaddingPresentations.readsL₂_comp hC hGE)
  have hL := Detectors.PaddingPresentations.readsL₂_comp hEE (Detectors.PaddingPresentations.readsL₂_comp hX
    (Detectors.PaddingPresentations.readsL₂_comp hjj (Detectors.PaddingPresentations.readsL₂_comp hM hjd)))
  have hR := Detectors.PaddingPresentations.readsL₂_comp hEE
    (Detectors.PaddingPresentations.readsL₂_comp hjj (Detectors.PaddingPresentations.readsL₂_comp hM hjd))
  exact Detectors.PaddingPresentations.readsL₂_unique hL (Detectors.PaddingPresentations.readsL₂_coord_congr hR
    (Detectors.selfAbsorb_core_smul JF JdF IsoP (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoP) _ PiF KF PmF
      ((Real.sqrt ((At) false).r : ℝ) : ℂ)⁻¹ (SymPlGH.Evaluation.Frames.Coord.copyMul ((At) false).G ≫ IsoP) rfl
      (cellJF_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellPiF_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellIsoF_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellIsoF_pdd_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((At) false).iso_iso
      (cellKF_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((At) false).pairMul_iso
      (cellCodeCable_copy_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw)).symm)

/-! ### The mirror probe -/

/-! ### The mirror probe -/

include h_vv lxfer hVe hpe hVz in
/-- **The passage of the total-zero lift of the mirror probe through its own probe is read** by the presentations of the
lift and of the probe as the cut by `P_DD` of the cable of the native self-exchange over the pair, conjugated by the
coordinate isometry of the lift (Lemma 15.16). -/
theorem cellSelfLetter_reads_true :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPt) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (LPt))
      (LetT).map ((JT ▷ XoT) ≫ CPT ≫ (XoT ◁ JdT)) := by
  have h := cellJLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer (AC) (IncD)
    (cellIncD_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    (cellIncD_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)
    true
    (cellLiftCut_readsMix_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
      r₀ hr₀ hw h_vv lxfer (AC) (IncD)
      (cellTNat_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftCut_hgNat_true_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz))
  refine Detectors.PaddingPresentations.readsL₂_coord_congr h ?_
  have hC : SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ true).Xo ⊗ (PJ true).Xo) ⊗ (PJ true).Xo)
      (Y := (PJ true).Xo ⊗ ((PJ true).Xo ⊗ (PJ true).Xo))
      (cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P) =
      CPT := by
    ext1
    simp only [SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_ofMat,
      SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft, SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight,
      cornerPairMat, Matrix.mul_assoc]
  have e := ofMat_unitorConj₂ (PJ true).Xo (wordTy (baseY ShoreCharged (shoreFine M xfer (rightFine M xfer)))
    ((cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (ReadWords.ShoreLetter.D true)).base) (cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P)
  refine (congrArg (fun F => (UT ▷ (PJ true).Xo) ≫ F ≫
    ((PJ true).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UT)) e).trans ?_
  change (UT ▷ (PJ true).Xo) ≫ ((((PJ true).Xo ◁ (ρ_ (PJ true).Xo).hom) ▷ (PJ true).Xo) ≫
    SymPlGH.Evaluation.Frames.Coord.ofMat (X := ((PJ true).Xo ⊗ (PJ true).Xo) ⊗ (PJ true).Xo)
      (Y := (PJ true).Xo ⊗ ((PJ true).Xo ⊗ (PJ true).Xo))
      (cornerPairMat ((d.exch true true).map star) (M.rightPDD d).P) ≫
    ((PJ true).Xo ◁ ((PJ true).Xo ◁ (ρ_ (PJ true).Xo).inv))) ≫
    ((PJ true).Xo ◁ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UT) = _
  exact Detectors.unitorConj_whisker UT _ _ _ hC

/-- The coordinate isometry of the total-zero lift of the mirror probe into the square has range projection `P_DD`. -/
theorem cellJT_proj : JdT ≫ JT = PiT :=
  unitorConj_range UT PiT
    (cellLiftU_true_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- `P_DD` of the mirror probe is idempotent in the coordinates of its square. -/
theorem cellPiT_idem : PiT ≫ PiT = PiT := by
  ext1
  exact (d.totalZeroPair_map_star_idem true).eq

/-- The adjoint of the coordinate isometry of the lift into the square. -/
theorem cellJT_adjoint : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint JT = JdT :=
  adjoint_comp_unitor UT

/-- The reading of the chain word of the square of the mirror probe as its power is the identity. -/
theorem cellPowRead_true :
    Detectors.Alpha.powRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) (id true) ((PLift) true).n =
      𝟙 _ := by
  change (_ ◁ (_ ◁ 𝟙 _)) = _
  simp only [MonoidalCategory.whiskerLeft_id]
  rfl

set_option maxHeartbeats 3200000 in
include h_vv lxfer hVe hpe hVz in
/-- **The self-crossing of the total-zero lift of the mirror probe is read** by the presentations of the lift: the cable
over the square of the probe of the cut of the native self-exchange, conjugated by the coordinate isometry of the lift
into the square (Section 15). -/
theorem cellSelfCross_reads_true :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (LPt) (LPt))
      (Detectors.PaddingPresentations.tensor (LPt) (LPt))
      (Detectors.Alpha.liftCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (PLift) true true)
      ((JT ⊗ₘ JT) ≫ passCableMap (CPT) (CPT) ≫ (JdT ⊗ₘ JdT)) := by
  have hL := cellSelfLetter_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have hU := Detectors.PaddingPresentations.readsL₂_throughUnit (LPt) (PJ true).left_cancel (PJ true).right_cancel
  have hW := readsL₂_cable (LetT) ((LetT).cable (Passage.throughUnit _)) hL (readsL₂_cable (LetT) _ hL hU)
  have hi := readsL₂_restrict_incl (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2)
    ((PLift) true).incl ((PLift) true).incl_iso (UT)
    (cellLiftU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLiftHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellLiftHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hg : Detectors.PaddingPresentations.ReadsL₂ (LPt)
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2)
      (Detectors.Alpha.liftPowRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) true) (UT) := by
    have e := cellPowRead_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw
    have e' : Detectors.Alpha.liftPowRead (D := ExtC) (S := (ExtC).side) (side := id) (PLift) true =
        ((PLift) true).incl := by
      unfold Detectors.Alpha.liftPowRead
      rw [e]
      exact Category.comp_id _
    exact (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (LPt)
      (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2) φ (UT)) e').mpr hi
  have h1 := Detectors.PaddingPresentations.readsL₂_whiskerLeft (LPt) hg
  have h3 := Detectors.PaddingPresentations.readsL₂_whiskerRight (LPt)
    (Detectors.PaddingPresentations.readsL₂_adjoint hg)
  rw [Detectors.Alpha.liftCross_eq_passive (Real) (Retr) (PLift) (URet) (UFixA) (Hut) (ULawA) true true]
  refine Detectors.PaddingPresentations.readsL₂_coord_congr
    (Detectors.PaddingPresentations.readsL₂_comp h1 (Detectors.PaddingPresentations.readsL₂_comp hW h3)) ?_
  exact Detectors.passive_cable_eq (UT) (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint UT) (CPT)
    ((congrArg (fun x => (CPT) ≫ ((PJ true).Xo ◁ x))
      (cellJT_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)).trans
      (Detectors.cut_idem_whisker _ _
        (cellPiT_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)))

/-- **The inclusion of the total-zero lift of the mirror probe into the square of the probe is read** as the coordinate
isometry of the lift followed by the right unitor. -/
theorem cellLiftIncl_reads_true :
    Detectors.PaddingPresentations.ReadsL₂ (LPt)
      (Detectors.PaddingPresentations.tensor (PJ true) (PJ true)) (jT) (JT) :=
  Detectors.PaddingPresentations.readsL₂_comp
    (readsL₂_restrict_incl (Detectors.PaddingPresentations.power ((ExtC).side true) (PJ true) 2)
      ((PLift) true).incl ((PLift) true).incl_iso (UT)
      (cellLiftU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellLiftHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))
    (Detectors.PaddingPresentations.readsL₂_whiskerLeft (PJ true)
      (Detectors.PaddingPresentations.readsL₂_rightUnitor (PJ true) (PJ true).left_cancel (PJ true).right_cancel))

/-- **The code projection of the mirror probe on its square is read at the matching cut** as the range projection of the
atom columns of its code. -/
theorem cellGradeE_readsJ_true :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (PJ true) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (PJ true)) ((GE) true)
      (((PX) true ⊗ₘ (PX) true) ≫ FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger IsoT ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) true ⊗ₘ (PX) true)) :=
    (Detectors.PaddingPresentations.readsL₂_of_restrictsL
      (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) true) ((RJ) true))
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) true) ((RJ) true))
      (cellGradeE_iso_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw d))

/-- **The pair product of the mirror probe is read at the matching cut** as the pair product of the coordinates. -/
theorem cellGradeComp_readsJ_true :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (PJ true) (PJ true))
        (Detectors.PaddingPresentations.tensor (PJ true) (PJ true)))
      (Detectors.PaddingPresentations.tensor (PJ true) (PJ true)) ((GComp) true)
      ((((PX) true ⊗ₘ (PX) true) ⊗ₘ ((PX) true ⊗ₘ (PX) true)) ≫
        Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of (XoC true).ι)
          (SymPlGH.Evaluation.Frames.Coord.of (XoC true).ι) (coordCopyCap (XoC true).ι) ≫
        SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ((PX) true ⊗ₘ (PX) true)) :=
    (Detectors.PaddingPresentations.readsL₂_of_restrictsL
      (cellPadIMw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (cellPadIHw_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
      (Detectors.PaddingPresentations.restrictsL_tensor
        (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) true) ((RJ) true))
        (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) true) ((RJ) true)))
      (Detectors.PaddingPresentations.restrictsL_tensor ((RJ) true) ((RJ) true))
      (cellGradeComp_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw))

/-- The reading of the code projection of the mirror probe at the matching cut is the range projection of the atom
columns, in the coordinates of the matching cut. -/
theorem cellGEJ_eq_true :
    (PXT2 ≫ FrobeniusAlgebra.isoRangeE SymPlGH.Evaluation.Frames.Coord.dagger IsoT ≫
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXT2) =
    (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT ≫ IsoPT :
      (PJ true).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (PJ true).Xo) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix XIT XIT ℂ) ⊗ₖ (1 : Matrix XIT XIT ℂ))ᴴ *
      (SymPlGH.Evaluation.Frames.Coord.mat IsoT * (SymPlGH.Evaluation.Frames.Coord.mat IsoT)ᴴ) *
      ((1 : Matrix XIT XIT ℂ) ⊗ₖ (1 : Matrix XIT XIT ℂ)) =
    SymPlGH.Evaluation.Frames.Coord.mat IsoT * (SymPlGH.Evaluation.Frames.Coord.mat IsoT)ᴴ
  rw [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The reading of the pair product of the mirror probe at the matching cut is the pair product of the coordinates. -/
theorem cellCompJ_eq_true :
    ((((PX) true ⊗ₘ (PX) true) ⊗ₘ ((PX) true ⊗ₘ (PX) true)) ≫
      Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XIT) (SymPlGH.Evaluation.Frames.Coord.of XIT)
        (coordCopyCap XIT) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint PXT2) = PmT := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show ((1 : Matrix XIT XIT ℂ) ⊗ₖ (1 : Matrix XIT XIT ℂ))ᴴ *
      SymPlGH.Evaluation.Frames.Coord.mat (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XIT)
        (SymPlGH.Evaluation.Frames.Coord.of XIT) (coordCopyCap XIT)) *
      (((1 : Matrix XIT XIT ℂ) ⊗ₖ (1 : Matrix XIT XIT ℂ)) ⊗ₖ ((1 : Matrix XIT XIT ℂ) ⊗ₖ (1 : Matrix XIT XIT ℂ))) =
    SymPlGH.Evaluation.Frames.Coord.mat (Record.NestedPair.pairMul (SymPlGH.Evaluation.Frames.Coord.of XIT)
        (SymPlGH.Evaluation.Frames.Coord.of XIT) (coordCopyCap XIT))
  rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The atom isometry of the code of the mirror probe is its atom chart. -/
theorem cellIsoT_mat :
    SymPlGH.Evaluation.Frames.Coord.mat IsoT = @id (Matrix (XIT × XIT) (Fin (d.s true)) ℂ) ((d.B true).map star) :=
  d.mat_starUniformAtoms_iso true

/-- The atom isometry of the code of the mirror probe lies in the range of `P_DD`. -/
theorem cellIsoT_pdd : IsoPT ≫ PiT = IsoPT := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (@id (Matrix (XIT × XIT) (XIT × XIT) ℂ) (M.rightPDD d).P) * SymPlGH.Evaluation.Frames.Coord.mat IsoT =
    SymPlGH.Evaluation.Frames.Coord.mat IsoT
  rw [cellIsoT_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw]
  exact d.totalZeroPair_map_star_mul_B true

/-- The adjoint of the atom isometry of the code of the mirror probe is fixed by `P_DD`. -/
theorem cellIsoT_pdd_adjoint :
    PiT ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT =
      SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (SymPlGH.Evaluation.Frames.Coord.mat IsoT)ᴴ * (@id (Matrix (XIT × XIT) (XIT × XIT) ℂ) (M.rightPDD d).P) =
    (SymPlGH.Evaluation.Frames.Coord.mat IsoT)ᴴ
  rw [cellIsoT_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw]
  exact d.B_map_star_adjoint_mul_totalZeroPair true

/-- `P_DD` of the mirror probe passes the cable of its native self-exchange over the pair, in coordinates. -/
theorem cellKT_comm : (PiT ▷ (PJ true).Xo) ≫ KT = KT ≫ ((PJ true).Xo ◁ PiT) := by
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  show (@id (Matrix (XIT × (XIT × XIT)) ((XIT × XIT) × XIT) ℂ) (pairCableMat ((d.exch true true).map star))) *
      ((@id (Matrix (XIT × XIT) (XIT × XIT) ℂ) (M.rightPDD d).P) ⊗ₖ (1 : Matrix XIT XIT ℂ)) =
    ((1 : Matrix XIT XIT ℂ) ⊗ₖ (@id (Matrix (XIT × XIT) (XIT × XIT) ℂ) (M.rightPDD d).P)) *
      (@id (Matrix (XIT × (XIT × XIT)) ((XIT × XIT) × XIT) ℂ) (pairCableMat ((d.exch true true).map star)))
  exact pairCable_comm_map_star _ _ (d.totalZeroPair_cable true true)

/-- **The compressed self-crossing of the mirror code is absorbed by its COPY product** in the coordinates of the
matching cut (Lemma 15.16). -/
theorem cellCodeCable_copy_true :
    (IsoPT ⊗ₘ IsoPT) ≫ passCableMap (KT) (KT) ≫
      (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT ⊗ₘ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT) ≫
      SymPlGH.Evaluation.Frames.Coord.copyMul ((At) true).G ≫ IsoPT =
    SymPlGH.Evaluation.Frames.Coord.copyMul ((At) true).G ≫ IsoPT := by
  have key : ∀ B : Matrix (FineProbeLabel pair.rightSupport pair.leftSupport true ×
      FineProbeLabel pair.rightSupport pair.leftSupport true) (Fin (d.s true)) ℂ, B = (d.B true).map star →
      (copyMatrix (Fin (d.s true)))ᴴ * ((B ⊗ₖ B)ᴴ * pairedCable ((d.exch true true).map star) * (B ⊗ₖ B)) =
        (copyMatrix (Fin (d.s true)))ᴴ := by
    intro B hB
    subst hB
    rw [← d.cross_map_star_eq_compress true]
    exact d.copy_cross_star true
  exact coord_cable_copy' (PJ true).Xo ((At) true).G ((d.exch true true).map star) IsoPT
    (key _ (cellIsoT_mat M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

include h_vv lxfer hVe hpe hVz in
/-- **The product of the code of the mirror probe absorbs the self-crossing of its total-zero lift on the code range**
(Lemma 15.17): on the total-zero lift `R` of the mirror probe, with `j : R → P ⊗ P` its inclusion into the square of the
probe, `e = j E j^*` the code projection and `m = (j ⊗ j) μ_E j^*` the product of the code,
`(e ⊗ e) c_(R,R) m = (e ⊗ e) m`. Read at the matching cut, the self-crossing is the cable over the pair of the native
self-exchange cut by `P̄_DD`, which compresses to the conjugated self-crossing of the fine code
(`FineCodeData.cross_map_star_eq_compress`),
fixed by its COPY product (Lemma 15.16, `FineCodeData.copy_cross_star`). -/
theorem cellCodeSelfAbsorb_true :
    ((jT ≫ (GE) true ≫ (EDagC).adjoint (jT)) ⊗ₘ (jT ≫ (GE) true ≫ (EDagC).adjoint (jT))) ≫
        Detectors.Alpha.liftCross (D := ExtC) (S := (ExtC).side) (side := id) (Real) (PLift) true true ≫
        (jT ⊗ₘ jT) ≫ (GMul) true ≫ (EDagC).adjoint (jT) =
      ((jT ≫ (GE) true ≫ (EDagC).adjoint (jT)) ⊗ₘ (jT ≫ (GE) true ≫ (EDagC).adjoint (jT))) ≫
        (jT ⊗ₘ jT) ≫ (GMul) true ≫ (EDagC).adjoint (jT) := by
  have hj := cellLiftIncl_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw
  have hjd := Detectors.PaddingPresentations.readsL₂_coord_congr (Detectors.PaddingPresentations.readsL₂_adjoint hj)
    (cellJT_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hGE := Detectors.PaddingPresentations.readsL₂_coord_congr
    (cellGradeE_readsJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellGEJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  have hC := Detectors.PaddingPresentations.readsL₂_coord_congr
    (cellGradeComp_readsJ_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw)
    (cellCompJ_eq_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
  have hX := cellSelfCross_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz
  have hE := Detectors.PaddingPresentations.readsL₂_comp hj (Detectors.PaddingPresentations.readsL₂_comp hGE hjd)
  have hEE := Detectors.PaddingPresentations.readsL₂_tensor hE hE
  have hjj := Detectors.PaddingPresentations.readsL₂_tensor hj hj
  have hM := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hGE hGE)
    (Detectors.PaddingPresentations.readsL₂_comp hC hGE)
  have hL := Detectors.PaddingPresentations.readsL₂_comp hEE (Detectors.PaddingPresentations.readsL₂_comp hX
    (Detectors.PaddingPresentations.readsL₂_comp hjj (Detectors.PaddingPresentations.readsL₂_comp hM hjd)))
  have hR := Detectors.PaddingPresentations.readsL₂_comp hEE
    (Detectors.PaddingPresentations.readsL₂_comp hjj (Detectors.PaddingPresentations.readsL₂_comp hM hjd))
  exact Detectors.PaddingPresentations.readsL₂_unique hL (Detectors.PaddingPresentations.readsL₂_coord_congr hR
    (Detectors.selfAbsorb_core_smul JT JdT IsoPT (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint IsoPT) _ PiT KT PmT
      ((Real.sqrt ((At) true).r : ℝ) : ℂ)⁻¹ (SymPlGH.Evaluation.Frames.Coord.copyMul ((At) true).G ≫ IsoPT) rfl
      (cellJT_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellPiT_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellIsoT_pdd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      (cellIsoT_pdd_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((At) true).iso_iso
      (cellKT_comm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
      ((At) true).pairMul_iso
      (cellCodeCable_copy_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw)).symm)

end SymPlGH.Evaluation.Odd.Record
