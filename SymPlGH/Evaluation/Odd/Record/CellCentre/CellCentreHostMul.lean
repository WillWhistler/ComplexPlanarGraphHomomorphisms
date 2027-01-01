module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Structure.CentreMulClosed
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeHostCode
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The product of the host restricted to the centre of the twisted vacuum (Lemmas 15.16 and 15.17)

Lemma 15.16 (the vacuum `A_0 ⊗_τ D_0` inside the host `P_t ⊗_τ P_f`), Lemma 15.17 (the centre `Z` of the twisted vacuum,
closed under the product).

* `cellHostIncl_mul`: **the product of the host restricted to the vacuum letters is the unscaled product of the
  twisted vacuum**, `(ι ⊗ ι) μ_C = μ₀ ι`;
* `cellCentreMul₀_eq`: the centre is closed under the unscaled product, `(Z ⊗ Z) μ₀ Z = (Z ⊗ Z) μ₀`;
* `zWordCode_probeHost_mul`: **the product of the host on the word of the two probes restricted along `ι` to the
  centre is the product of the code of the centre**, `(e_Z ⊗ e_Z)(ι ⊗ ι) μ_C = μ_Z ι` (the premise of
  `carriedCopy_prod`).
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
open SymPlGH.Evaluation.Symmetric (sepMorW)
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
  (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
    ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      x).wordPassage))
  (symm : Detectors.Alpha.LiftSymm
    (D := cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (S := (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side)
    (side := id)
    (fun k => (cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      k).toReal)
    (cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw))

open scoped Notation.ExtC RNatCell.Notation.EDagC RNatCell.Notation.EActC Notation.Lifts_cellJ Notation.UReal_cellJ Notation.Fix_cellJ
  Notation.Hut_cellJ Notation.Vac RNatCell.Notation.LObj

variable (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.BraidedN RNatCell.Notation.HostN Notation.CentreN RNatCell.Notation.AW Notation.IncC
  RNatCell.Notation.VacE Notation.CrossE Notation.Co Notation.muC Notation.etaC Notation.Incl Notation.Ev
  RNatCell.Notation.Vp RNatCell.Notation.Lam Notation.Mul₀ Notation.Unit₀ Notation.PW_cellHost Notation.ιU

include h_vv lxfer hVe hpe hVz in
/-- **The product of the host restricted to the vacuum letters is the unscaled product of the twisted vacuum**
(Lemma 15.16), as maps of words: `(ι ⊗ ι) μ_C = μ₀ ι`. -/
theorem cellHostIncl_mul : ((ιU) ⊗ₘ (ιU)) ≫ (InducedCategory.homMk (muC) : (PW) ⊗ (PW) ⟶ (PW)) = (Mul₀) ≫ (ιU) := by
  have h0 := cellHostMul₀_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw vacLaw symm h_vv lxfer hVe hpe hVz
  have hc := cellHostMul_closed M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have e1 : (((ιU) ⊗ₘ (ιU)) ≫ (InducedCategory.homMk (muC) : (PW) ⊗ (PW) ⟶ (PW))).hom =
      ((Incl) ⊗ₘ (Incl)) ≫ (muC) := rfl
  have e2 : ((Mul₀) ≫ (ιU)).hom = (Mul₀).hom ≫ (Incl) := rfl
  have e4 : ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl) ≫ (Incl) =
      (((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl)) ≫ (Incl) := by
    simp only [Category.assoc]
  have e3 : ((Incl) ⊗ₘ (Incl)) ≫ (muC) ≫ (EDagC).adjoint (Incl) ≫ (Incl) = (Mul₀).hom ≫ (Incl) :=
    e4.trans (congrArg (fun f => f ≫ (Incl)) h0).symm
  exact InducedCategory.hom_ext (e1.trans (hc.symm.trans (e3.trans e2.symm)))

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ιP

set_option hygiene false in
local notation "CNY" => cellLastCentreN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
