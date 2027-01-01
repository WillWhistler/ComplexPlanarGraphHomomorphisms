module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCorner
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The corner data of the joint crossing at the cell of the last pair of slots (Section 15)

Lemma 15.16 (the unitary `C : P Q -> Q P` with `e`-corner `e F(tau)`; its corner `C_0 := e F(tau)`
is an actual unitary with both unit flips),
Lemma 13.19.

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`), with the corner data `hVe`, `hpe`, `hVz` of the
cell:

* `cellCrossC_actual`, `cellExtCrossE_actual`: the conjugate of the crossing of the corners on the probes is actual on
  the words of the cell and on these words, by the generic statement `cellCross_actual_of` at the class of the opened
  members;
* `cellCoreP_mul_hom`, `cellCoreP_unit_hom`, `cellCoreQ_mul_hom`, `cellCoreQ_unit_hom`: the probes of the chains of the
  cell are the descended probes of the two shores at the slots of the cell;
* `cellExtCornerE`: **the corner data of the joint crossing at the cell**: the corners `e calA`, `e calD`, their
  inclusions into the probes and the crossing of the corners (`cellIncA`, `cellIncB`, `cellTau` at the cell), at the
  position `e = z^L_{l₀} z^R_{r₀}` of the cell (`cellPosE`).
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
open scoped Kronecker


without_info_trees
open scoped RNatCell.Notation.Core

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PRC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SL" => cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SR" => cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "AlgA" => (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).retract.alg

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "AlgB" => (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).retract.alg

without_info_trees
open scoped RNatCell.Notation.IA

without_info_trees
open scoped RNatCell.Notation.IB

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "TauC" => cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CCross" => CornerCross.cross (A := AlgA) (B := AlgB) (IA) (IB) (TauC)

without_info_trees
open scoped RNatCell.Notation.EActC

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
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))


/-- The conjugate of the crossing of the corners on the probes of the cell is actual on the words of the chains of the
cell, over the members opened by the slots before the last two (Lemmas 13.19 and 15.16). -/
theorem cellCrossC_actual :
    (InducedCategory.homMk ((CCross)) :
      (Core).P.obj ⊗ (Core).Q.obj ⟶ (Core).Q.obj ⊗ (Core).P.obj) ∈
        (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw).actual :=
  mem_rangeLetterAct_of_transport _
    (cellCross_actual_of M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
      (cellOpenedAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw)
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw)
      (cellRangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      (cellRangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
      ((jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        (C := C) (finite := finite)).rangeActual_shoreTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
          conj keep roots))

/-- The conjugate of the crossing of the corners on the probes of the cell is actual on the words with the projection
letters (Lemmas 13.19 and 15.16), over the members opened by the slots before the last two. -/
theorem cellExtCrossE_actual :
    (InducedCategory.homMk ((CCross)) :
      (ExtC).P.obj ⊗ (ExtC).Q.obj ⟶ (ExtC).Q.obj ⊗ (ExtC).P.obj) ∈ (EActC).actual := by
  have hE := ReadWords.extAct_inl _ _ _ _ _ _
    (cellCrossC_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
  have e : ReadWords.inlHom (B' := PRC) (InducedCategory.homMk ((CCross)) :
      (Core).P.obj ⊗ (Core).Q.obj ⟶ (Core).Q.obj ⊗ (Core).P.obj) =
      (InducedCategory.homMk ((CCross)) :
        (ExtC).P.obj ⊗ (ExtC).Q.obj ⟶ (ExtC).Q.obj ⊗ (ExtC).P.obj) := by
    apply InducedCategory.hom_ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (CCross) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (CCross)
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact (congrArg (· ∈ (EActC).actual) e).mp hE

/-- The product of the left probe on the words with the projection letters reads as that of the chain of the cell. -/
theorem cellExtP_mul_homE : (ExtC).P.mul.hom = (Core).P.mul.hom := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (Core).P.mul.hom ≫ 𝟙 _ = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The product of the mirror probe on the words with the projection letters reads as that of the chain of the
cell. -/
theorem cellExtQ_mul_homE : (ExtC).Q.mul.hom = (Core).Q.mul.hom := by
  change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (Core).Q.mul.hom ≫ 𝟙 _ = _
  simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- The unit of the left probe on the words with the projection letters reads as that of the chain of the cell. -/
theorem cellExtP_unit_homE : (ExtC).P.unit.hom = (Core).P.unit.hom := by
  change 𝟙 _ ≫ (Core).P.unit.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

/-- The unit of the mirror probe on the words with the projection letters reads as that of the chain of the cell. -/
theorem cellExtQ_unit_homE : (ExtC).Q.unit.hom = (Core).Q.unit.hom := by
  change 𝟙 _ ≫ (Core).Q.unit.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1100000 in
/-- The product of the left probe of the chain of the cell is that of the descended probe of the left shore at `r₀`. -/
theorem cellCoreP_mul_hom : (Core).P.mul.hom =
    ((SL).probe.toFrobeniusP' (BimCat.cutEnd_evNorm (SL).htr (SL).hca (SL).hc)).mul :=
  rfl

set_option maxHeartbeats 500000 in
/-- The unit of the left probe of the chain of the cell is that of the descended probe of the left shore at `r₀`. -/
theorem cellCoreP_unit_hom : (Core).P.unit.hom =
    ((SL).probe.toFrobeniusP' (BimCat.cutEnd_evNorm (SL).htr (SL).hca (SL).hc)).unit :=
  rfl

set_option maxHeartbeats 1400000 in
/-- The product of the mirror probe of the chain of the cell is that of the descended probe of the mirror shore at
`l₀`. -/
theorem cellCoreQ_mul_hom : (Core).Q.mul.hom =
    ((SR).probe.toFrobeniusP' (BimCat.cutEnd_evNorm (SR).htr (SR).hca (SR).hc)).mul :=
  rfl

set_option maxHeartbeats 500000 in
/-- The unit of the mirror probe of the chain of the cell is that of the descended probe of the mirror shore at
`l₀`. -/
theorem cellCoreQ_unit_hom : (Core).Q.unit.hom =
    ((SR).probe.toFrobeniusP' (BimCat.cutEnd_evNorm (SR).htr (SR).hca (SR).hc)).unit :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The corner data of the joint crossing at the cell of the last pair of slots** (Lemma 15.16), over the
members opened by the slots before the last two: the corners `e calA`, `e calD` of the two descended probes, their
inclusions into the probes and the crossing of the corners (`cellIncA`, `cellIncB`, `cellTau` at the cell), at the
position `e = z^L_{l₀} z^R_{r₀}` of the cell; the faithfulness of `eW` and `Wᵛe` from the full support of the wires at
the cell. -/
noncomputable def cellExtCornerE :
    (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).JointCorner where
  e := cellPosE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  e_idem := cellPosE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  e_adjoint := cellPosE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  e_actual := cellPosE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  e_P := cellPosE_P M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  e_Q := cellPosE_Q M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  faith_W := cellPosE_faith_W M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  faith_Wd := cellPosE_faith_Wd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  A := AlgA
  B := AlgB
  iA := IA
  iB := IB
  iA_iso := cellIncA_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
  iA_range := (cellIncA_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).trans
    (congrArg (unitLeft · _)
      (cellPosE_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm)
  iA_mul := (congrArg (((IA) ⊗ₘ (IA)) ≫ ·)
    ((cellExtP_mul_homE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).trans
      (cellCoreP_mul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw))).trans (cellIncA_mul M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).symm
  iA_unit := (cellIncA_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).trans
    (congrArg₂ (fun u z => u ≫ unitLeft z _)
      ((cellExtP_unit_homE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).trans (cellCoreP_unit_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw)).symm
      (cellPosE_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm)
  iB_iso := cellIncB_iso M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz
  iB_range := (cellIncB_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).trans
    (congrArg (unitLeft · _)
      (cellPosE_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm)
  iB_mul := (congrArg (((IB) ⊗ₘ (IB)) ≫ ·)
    ((cellExtQ_mul_homE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).trans
      (cellCoreQ_mul_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw))).trans (cellIncB_mul M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).symm
  iB_unit := (cellIncB_unit M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).trans
    (congrArg₂ (fun u z => u ≫ unitLeft z _)
      ((cellExtQ_unit_homE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).trans (cellCoreQ_unit_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw)).symm
      (cellPosE_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm)
  τ := TauC
  τ_unitary_left := (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).unitary'
  τ_unitary_right := (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).unitary
  cross_actual := cellExtCrossE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz
  τ_unit_A := (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).unitL
  τ_unit_B := (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).unit_r'
  τ_nest := (cellTau_twist M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz).nestedCups

end SymPlGH.Evaluation.Odd.Record
