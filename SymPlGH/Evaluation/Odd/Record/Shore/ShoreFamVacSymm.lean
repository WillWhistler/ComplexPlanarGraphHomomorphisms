module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacRetract
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacFamily
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamExchSymm
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The symmetry of the crossings of the vacuum lifts of all the shores (Section 15)

Section 15 (the total-zero lifts of both chains generate a symmetric C*-tensor category:
`c_(Y,X) c_(X,Y) = 1` for any two of its objects; linear combinations, direct sums and the splitting of
intertwining projections keep these properties).

* `famVacLifts_symm`: **(Section 15) for every pair of vacuum lifts of the shores** (the same lift, two lifts of
  different sorts, two lifts of one sort at different positions): the vacuum lift of a shore splits off the total-zero
  lift of the shore after the unit of the probe (`famVacLifts_symm_of`), whose crossings are symmetric
  (`famLifts_symm`);
* `famVacDetector_symm`: the double passages of the detectors of the vacuum lifts are trivial.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)

local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

open scoped Notation.Ext Notation.Sides Notation.VacLift Notation.UReal

include l₀ hl₀ r₀ hr₀ h_vv in
/-- **(Section 15) for every pair of vacuum lifts of the shores**: the vacuum fixes the unit of the probe
(`famVacE_unit`), the vacuum lift fixes the tensor of units (`famVacLift_fix`), and the crossings of the total-zero
lifts of the shores are symmetric (`famLifts_symm`, on the shores in lexicographic form), so `famVacLifts_symm_of`
applies. -/
theorem famVacLifts_symm (lxfer : LocalToFine D period M.X hl hr) :
    Detectors.Alpha.LiftSymm (D := Ext) (S := Sides) (side := id) (fun k => ((UReal) k).toReal) (VacLift) :=
  famVacLifts_symm_of M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw h_vv c₀ lxfer (famVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)
    (famVacLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀)
    (famLifts_symm M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw h_vv c₀ lxfer
      (famLifts_anchorLaw M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        h_vv c₀ lxfer))


/- `VF`: the detector family of the vacuum lifts of all the shores (`famVacFamily`), at the transfer `lxfer`. -/
set_option hygiene false in
local notation "VF" => famVacFamily M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
  hr₀ hw h_vv c₀ lxfer

end SymPlGH.Evaluation.Odd.Record
