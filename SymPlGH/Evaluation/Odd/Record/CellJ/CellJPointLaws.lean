module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagCell
public import SymPlGH.Evaluation.Odd.Structure.RangePullPoint
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The scaled diagonal of the centre is a central idempotent point of the comparison code (Lemma 15.17)

Lemma 15.17 (the inclusion of their units uses the diagonal of Z and is a central
idempotent by the product computation; the unit `n^(1/2) ι ⊗ ι / d_B`).

* `Structure.rangeCut_mul_self_smul`: an idempotent point of `J` up to a scalar is idempotent up to the same scalar for
  the product on any range `P` inside `J`;
* `Structure.RangeFrobenius.pointLaws_of_raw`: for a range Frobenius algebra whose product is a multiple `m` of the
  product `(P ⊗ P) raw P` on its range `P ⊆ J`, and a point `D` of `P` central for the product on `J`, idempotent up
  to `r⁻¹` and with the unit a multiple of `D K`, the point `(r / m) D` is a central idempotent point with the unit a
  map out of it;
* `cellJDiag_pointLaws`: at the cell, the diagonal `D` of the centre scaled by `d_B k² / m` (`d_B`, `k` the scales of
  the vacuum of a fine cut) is such a point for every range Frobenius algebra on a subrange of `J′` with the product
  `m (P ⊗ P) raw P` and the unit a multiple of `ι ⊗ ι`; the unit is the point followed by `1 ⊗ η^* η`.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section CutRangeSmul

variable {X : C} (J P : X ⟶ X) (raw : X ⊗ X ⟶ X) (q : 𝟙_ C ⟶ X)

/-- **A point of the range `P ⊆ J` idempotent up to a scalar for the product on `J` is idempotent up to the same
scalar for the product on `P`.** -/
theorem rangeCut_mul_self_smul (hPJ : P ≫ J = P) (hJP : J ≫ P = P) (hq : q ≫ P = q) (s : ℂ)
    (hx : q ≫ (λ_ X).inv ≫ (q ▷ X) ≫ ((J ⊗ₘ J) ≫ raw ≫ J) = s • q) :
    q ≫ (λ_ X).inv ≫ (q ▷ X) ≫ ((P ⊗ₘ P) ≫ raw ≫ P) = s • q := by
  have hL : q ≫ (λ_ X).inv ≫ (q ▷ X) ≫ (P ⊗ₘ P) = q ≫ (λ_ X).inv ≫ (q ▷ X) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hq, MonoidalCategory.tensorHom_def',
      ← Category.assoc (λ_ X).inv, ← leftUnitor_inv_naturality, ← Category.assoc q, ← Category.assoc q, hq,
      Category.assoc, tensorHom_id]
  rw [rangeCut_mul_eq J P raw hPJ hJP, reassoc_of% hL]
  simp only [Category.assoc] at hx ⊢
  rw [reassoc_of% hx, Linear.smul_comp, hq]

end CutRangeSmul

namespace RangeFrobenius

variable {D : MonoidalDagger C} {X : C}

/-- **The point laws of a scaled central point idempotent up to a scalar** (Lemma 15.17): for a range Frobenius algebra
`B` on `P ⊆ J` with product `m (P ⊗ P) raw P` and unit `u (D K)`, a point `D` of `P` central for `(J ⊗ J) raw J` with
`D (D ⊗ 1) (J ⊗ J) raw J = r⁻¹ D` gives the central idempotent point `(r / m) D` of `B` with the unit
`(r / m) D ≫ (u m / r) K`. -/
theorem pointLaws_of_raw (B : RangeFrobenius D X) (J : X ⟶ X) (raw : X ⊗ X ⟶ X) (P : 𝟙_ C ⟶ X) (K : X ⟶ X)
    {m u r : ℂ} (hm : m ≠ 0) (hr : r ≠ 0) (hBJ : B.e ≫ J = B.e) (hJB : J ≫ B.e = B.e) (hP : P ≫ B.e = P)
    (hBm : B.mul = m • ((B.e ⊗ₘ B.e) ≫ raw ≫ B.e)) (hBu : B.unit = u • (P ≫ K))
    (hc : (λ_ X).inv ≫ (P ▷ X) ≫ ((J ⊗ₘ J) ≫ raw ≫ J) = (ρ_ X).inv ≫ (X ◁ P) ≫ ((J ⊗ₘ J) ≫ raw ≫ J))
    (hx : P ≫ (λ_ X).inv ≫ (P ▷ X) ≫ ((J ⊗ₘ J) ≫ raw ≫ J) = r⁻¹ • P) :
    ((r / m) • P) ≫ B.e = (r / m) • P ∧
      carrierL B.mul ((r / m) • P) = carrierR B.mul ((r / m) • P) ∧
      ((r / m) • P) ≫ carrierL B.mul ((r / m) • P) = (r / m) • P ∧
      B.unit = ((r / m) • P) ≫ ((u * m / r) • K) := by
  have hcP := rangeCut_central J B.e raw P hBJ hJB hP hc
  have hxP := rangeCut_mul_self_smul J B.e raw P hBJ hJB hP r⁻¹ hx
  refine ⟨by rw [Linear.smul_comp, hP], ?_, ?_, ?_⟩
  · unfold carrierL carrierR
    rw [hBm]
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    rw [hcP]
  · unfold carrierL
    rw [hBm, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul,
      Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hxP, smul_smul, smul_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp
  · rw [hBu, Linear.smul_comp, Linear.comp_smul, smul_smul]
    first | refine congrArg (fun t => t • _) ?_ | congr 1
    field_simp

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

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
open scoped Notation.PLift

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
open scoped Notation.Pre

without_info_trees
open scoped Notation.LetM

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.LetH

without_info_trees
open scoped RNatCell.Notation.VL

without_info_trees
open scoped Notation.XoC

without_info_trees
open scoped Notation.PX

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped RNatCell.Notation.UVF

without_info_trees
open scoped RNatCell.Notation.UVT

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.QC

without_info_trees
open scoped Notation.UPr

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped RNatCell.Notation.kk

without_info_trees
open scoped Notation.EtaΦ

without_info_trees
open scoped Notation.MulΦ

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.τc

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.VpΦ

without_info_trees
open scoped Notation.EΦ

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
open scoped Notation.RgC

without_info_trees
open scoped Notation.RawC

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




set_option maxHeartbeats 2000000 in
/-- **The scaled diagonal of the centre is a central idempotent point of every range Frobenius algebra on a subrange
of `J′` with the product `m (P ⊗ P) raw P`** (Lemma 15.17), the unit being a multiple of `ι ⊗ ι`: with `r = d_B k²`
the scales of the vacuum of a fine cut of the conjugate-mirror datum, the point is `(r / m) D` and the unit is the
point followed by `(u m / r) (1 ⊗ η^* η)`. -/
theorem cellJDiag_pointLaws (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero)))
    (B : RangeFrobenius (EDagC) ((Co) ⊗ (Co))) {m u : ℂ} (hm : m ≠ 0) (hBJ : B.e ≫ (RgC) = B.e)
    (hJB : (RgC) ≫ B.e = B.e)
    (hP : cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz ≫ B.e = cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer hVe hpe hVz)
    (hBm : B.mul = m • ((B.e ⊗ₘ B.e) ≫ (RawC) ≫ B.e))
    (hBu : B.unit = u • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))) :
    type_of% (RangeFrobenius.pointLaws_of_raw B (RgC) (RawC)
      (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) ((Co) ◁ ((EDagC).adjoint (etaC) ≫ (etaC))) (u := u)
      (r := ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) hm c.jMulScale_ne_zero hBJ hJB hP
      hBm (hBu.trans (congrArg (u • ·) (cellJDiag_unit_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv)))
      (cellJDiag_central_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        h_vv lxfer hVe hpe hVz c hv hT hTc)
      (cellJDiag_mul_self_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        h_vv lxfer hVe hpe hVz c hv hT hTc)) :=
  RangeFrobenius.pointLaws_of_raw B (RgC) (RawC)
    (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz) ((Co) ◁ ((EDagC).adjoint (etaC) ≫ (etaC))) (u := u)
    (r := ((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2)) hm c.jMulScale_ne_zero hBJ hJB hP
    hBm (hBu.trans (congrArg (u • ·) (cellJDiag_unit_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hv)))
    (cellJDiag_central_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c hv hT hTc)
    (cellJDiag_mul_self_raw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c hv hT hTc)

end SymPlGH.Evaluation.Odd.Record
