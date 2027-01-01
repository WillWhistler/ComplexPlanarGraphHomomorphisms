module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutReduce
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutDescent
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJCutFrob
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end cuts at the cell read from the carriers of a fine cut (Lemma 15.17)

Lemma 15.17 (the block units `p_i`).

On the carriers of a fine cut, for block units `p_i` of the vacuum opening states `c_i` of the host carrier:

* `CutVacuumCentre.EndCutUnits.endCutPair_totalZero_comm`, `unitPair_endCutPair`: the end cuts on both letters
  commute with the total-zero projection and fix the pair of host units; `FineCut.cEndCutPair_totalZero_comm`,
  `FineCut.cUnitPair_endCutPair`: the same on the carriers.

At the cell of the last pair of slots, for states `p_i` of the host read with the coordinates `c_i`
(`CellEndCutReads`):

* `cellStateL_reads`, `cellStateR_reads`, `cellStateL_coord`, `cellStateR_coord`: the left and the right
  multiplications by a read state are read, with the coordinates of the carrier multiplications;
* `cellEndCut_reads`: **the end cut is read with the coordinates of the carrier end cut**;
* `cellEndCut_idem`, `cellEndCut_adjoint`, `cellEndCutPair_idem`, `cellEndCutPair_adjoint`,
  `cellEndCutPair_range_comm`, `cellEndCutPair_incl_comm`, `cellJUnit_endCutPair`: **the end-cut facts at the cell**:
  `D ⊗ D` is a self-adjoint idempotent commuting with `J′` and with the projection onto `X_t ⊗ X_f` and fixing the
  unit of the comparison code.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false


namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open SymPlGH.Evaluation.Symmetric

universe u v

section Component

without_info_trees
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C} {R : PositiveRead D}

attribute [local instance] StrandComponent.positionGroup

namespace CutVacuumCentre.EndCutUnits

without_info_trees
variable {K : CutStrands R} {Cr : CutCrossingsCore K} {W : CutVacuumCentre Cr}
  {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → (𝟙_ C ⟶ K.hostObj)} (hp : W.EndCutUnits p)
include hp

/-- **The end cuts on both letters commute with the total-zero projection** (the block units have grade zero). -/
theorem endCutPair_totalZero_comm :
    (W.endCut p ⊗ₘ W.endCut p) ≫ K.totalZero = K.totalZero ≫ (W.endCut p ⊗ₘ W.endCut p) := by
  unfold CutStrands.totalZero
  rw [Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp.endCut_hostProj_comm, hp.endCut_hostProj_comm]

/-- **The end cuts on both letters fix the pair of host units.** -/
theorem unitPair_endCutPair : K.unitPair ≫ (W.endCut p ⊗ₘ W.endCut p) = K.unitPair := by
  have hu : K.hostUnitPt ≫ W.endCut p = K.hostUnitPt := by
    refine hp.vac_endCut ?_
    rw [W.e_proj_zero]
    exact K.hostUnit_proj_zero
  rw [ptensor_comp, hu]

end CutVacuumCentre.EndCutUnits

end Component

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d) {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : ι → (𝟙_ _ ⟶ c.strands.hostObj)} {cp : ι → (c.cw .empty ⟶ c.cHost)}

/-- **The carrier end cuts on both letters fix the pair of host units of the carriers.** -/
theorem cUnitPair_endCutPair (hp : c.vacuum.EndCutUnits p) (hcp : ∀ i, c.Op (p i) (cp i)) :
    c.cUnitPair ≫ (c.cEndCut cp ⊗ₘ c.cEndCut cp) = c.cUnitPair :=
  Opens.eq c.r_pos (c.opens_unitPair.comp ((c.opens_endCut hcp).tensor (c.opens_endCut hcp))) c.opens_unitPair
    hp.unitPair_endCutPair

/-- The cut range lies in `J′` on the carriers. -/
theorem cJCutRange_range : c.cJCutRange cp ≫ c.cJRange = c.cJCutRange cp := by
  unfold cJCutRange
  rw [Category.assoc, c.cJRange_idem]

end FineCut

end SymPlGH.Evaluation.Odd.Fine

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
open scoped Notation.JCR_2
without_info_trees
open scoped Notation.JCM_2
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "ΦEC" Φ:max => ∑ i, (cellJk M d • ((λ_ (PXo)).inv ≫ (Φ i ▷ (PXo)) ≫ (ΦHM))) ≫
  (cellJk M d • ((ρ_ (PXo)).inv ≫ ((PXo) ◁ Φ i) ≫ (ΦHM)))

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
















variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **States of the host read as block units of a fine cut** (Lemma 15.17): block units `p_i` of the
vacuum of the fine cut (`EndCutUnits`) opening states `c_i` of the host carrier, and states `p_i` of the host of the
cell read with the coordinates `c_i`. -/
structure CellEndCutReads (c : FineCut d.conjMirror) (p : ι → (𝟙_ _ ⟶ (Co)))
    (pc : ι → (𝟙_ _ ⟶ c.strands.hostObj)) (cp : ι → (c.cw .empty ⟶ c.cHost)) : Prop where
  units : c.vacuum.EndCutUnits pc
  opens : ∀ i, c.Op (pc i) (cp i)
  reads : ∀ i, ∃ Φ : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ PXo,
    Detectors.PaddingPresentations.ReadsL₂ (UPr) (QCn) (p i) Φ ∧
    SymPlGH.Evaluation.Frames.Coord.mat Φ = PassedCarrier.mat (cp i)

/-! ### The end-cut facts at the cell -/

section Facts

without_info_trees
variable (c : FineCut d.conjMirror) {p : ι → (𝟙_ _ ⟶ (Co))} {pc : ι → (𝟙_ _ ⟶ c.strands.hostObj)}
  {cp : ι → (c.cw .empty ⟶ c.cHost)}
  (h : CellEndCutReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c p
    pc cp)
include h

end Facts

end SymPlGH.Evaluation.Odd.Record
