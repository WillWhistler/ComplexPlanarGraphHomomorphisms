module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.EndCupInputsReads
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Both cup inputs at the cell (Lemma 15.17)

Lemma 15.17 (the controlled cup of the centre on the pair of host letters).

At the cell, the host cup `η ≫ μ^*` with the vacuum projection and the twisted loop satisfy the cup inputs of the end
cut (`cell_end_cup_inputs`), read from the fine cut of the conjugate mirror.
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
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.PJ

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
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped Notation.PXo

without_info_trees
open scoped Notation.UPr_2

without_info_trees
open scoped Notation.EActC

without_info_trees
open scoped Notation.VPass

without_info_trees
open scoped Notation.JCR

without_info_trees
open scoped Notation.QP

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

set_option maxHeartbeats 4000000 in
/-- Both cup inputs at the cell, from the vacuum reads of the comparison code. -/
theorem cell_end_cup_inputs (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    EndCupInputs ((etaC) ≫ (EDagC).adjoint (muC)) (Ev) (LamC) := by
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have cU := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have cM := cellHostMul_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have cE := cellJVacEΦ_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hL := hLr hv
  have cL := hLc c
  have hc := Detectors.PaddingPresentations.readsL₂_comp hU (Detectors.PaddingPresentations.readsL₂_adjoint hM)
  refine endCupInputs_of_reads (QCn) (PJ true).left_cancel (PJ true).right_cancel hc hE hL ?_
  have hKm := (SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
    ((coord_dagger_mat _).trans (congrArg Matrix.conjTranspose cM)) cU)
  suffices key : ∀ (K : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (QCn).Xo ⊗ (QCn).Xo)
      (E L : (QCn).Xo ⟶ (QCn).Xo),
      SymPlGH.Evaluation.Frames.Coord.mat K = (PassedCarrier.mat c.cHostMul)ᴴ * PassedCarrier.mat c.cHostUnit →
      SymPlGH.Evaluation.Frames.Coord.mat E = PassedCarrier.mat c.cVacE →
      SymPlGH.Evaluation.Frames.Coord.mat L = PassedCarrier.mat c.cLoop → EndCupInputs K E L from
    key _ _ _ hKm cE cL
  intro K E L hK hE' hL'
  have h₁ := congrArg PassedCarrier.mat c.vacuumCup_inputs.1
  have h₂ := congrArg PassedCarrier.mat c.vacuumCup_inputs.2
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft, PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_tensorHom, FineCut.cHostCup, PassedCarrier.mat_adj] at h₁ h₂
  constructor <;> apply SymPlGH.Evaluation.Frames.Coord.hom_ext <;>
    simp only [SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft,
      SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight, SymPlGH.Evaluation.Frames.Coord.mat_tensorHom, hK, hE', hL']
  · exact h₁
  · exact h₂
end SymPlGH.Evaluation.Odd.Record
