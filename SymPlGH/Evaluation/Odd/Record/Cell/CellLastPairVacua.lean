module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftAlphabet
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The vacuum lifts of the two probes at the cell of the last pair of slots (Lemmas 15.16 and 15.17)

Lemma 15.16 (the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum projection), Lemma 15.16 (the anchored
realizations: the probes realized by their units, the lifts by their inclusions), Lemma 15.17 (the realization of a
lift at a pair of slots), Lemma 15.17 (the vacua of the two probes), Lemma 15.16 (the rows of the vacuum).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`, whose sides are the left probe `false` at the
slot `r₀` and the mirror probe `true` at the slot `l₀`):

* `cellProbeVac`: **the vacuum of the probe of each shore at the cell**, the descent of the cut opened vacuum of `D_L`,
  `D_R`; idempotent, self-adjoint, a supported actual map, natural for the chain of its shore and its genuine mate;
* `cellVacE`: the vacuum on the words with the projection letters, with its unit, exposed and vacuum rows
  (`cellVacE_unit`, `cellVacE_exposed`, `cellVacE_vacuum`, Lemma 15.16) at the size `cellVacScale` of the vacuum block;
* `cellVacLift`: **the one-letter vacuum lift of each probe at the cell**, the range of the vacuum on the first power
  of the probe split by its projection letter (`cellVacLift_proj`); `cellLastLift_fix`: its projection fixes the
  tensor of units.
-/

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
open scoped RNatCell.Notation.Core

without_info_trees
open scoped RNatCell.Notation.ChAct

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PRC

without_info_trees
open scoped RNatCell.Notation.EDagC

without_info_trees
open scoped RNatCell.Notation.EActC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "Vac" => cellProbeVac M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VacW" => cellProbeVacW M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

without_info_trees
open scoped RNatCell.Notation.VacE

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VacPow" => cellVacPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VSplit" => cellVacSplit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

without_info_trees
open scoped Notation.Lifts_cellJ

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

/-! ### The vacuum of the probe of each shore at the cell -/

/-- **The vacuum of the probe of each shore at the cell** (Lemmas 15.16 and 15.17): the descent of the cut opened vacuum
`F(P₀)`, of `D_L` at the left shore (`false`, at the slot `r₀`) and of `D_R` at the mirror shore (`true`, at the slot
`l₀`). -/
abbrev cellProbeVac : ∀ b : Bool, (Pre).toShores.read (.P b) ⟶ (Pre).toShores.read (.P b)
  | false => M.leftSide.probeVac (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)
  | true => M.rightSide.probeVac (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)

/-- The vacuum of the probe of each shore at the cell is idempotent. -/
theorem cellProbeVac_idem : ∀ b, (Vac) b ≫ (Vac) b = (Vac) b
  | false => M.leftSide.probeVac_idem (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _
  | true => M.rightSide.probeVac_idem (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _

/-- The vacuum of the probe of each shore at the cell is self-adjoint. -/
theorem cellProbeVac_adjoint : ∀ b, BimCat.adj ((Vac) b) = (Vac) b
  | false => M.leftSide.probeVac_adjoint (M.leftVacuum d) O hV hp _ pDL pAR pL1 pLv _
  | true => M.rightSide.probeVac_adjoint (M.rightVacuum d) O hV hp _ pDR pAL pR1 pRv _

/-- **The vacuum of the probe of each shore at the cell is a supported actual map** (Lemma 15.16). -/
theorem cellProbeVac_actual : ∀ b,
    (InducedCategory.homMk ((Vac) b) :
      @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P b)) (.letter (.P b))) ∈ (ChAct).actual
  | false => mem_rangeLetterAct_of_transport _
      (cellRangeActual_vacL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
  | true => mem_rangeLetterAct_of_transport _
      (cellRangeActual_vacR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- **The vacuum of the probe of each shore at the cell is natural for the chain of the shore**
(Lemma 15.16: `P_B` passes
the S-host and the seed cables). -/
theorem cellProbeVac_chain : ∀ b, ((Vac) b ▷ (Pre).toShores.Wi.W) ≫ ((Pre).toShores.sh b).S.chainPassage.map =
    ((Pre).toShores.sh b).S.chainPassage.map ≫ ((Pre).toShores.Wi.W ◁ (Vac) b)
  | false => cellVacL_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀
  | true => cellVacR_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

/-- **The vacuum of the probe of each shore at the cell is natural for the genuine mate of the chain.** -/
theorem cellProbeVac_mate : ∀ b, ((Vac) b ▷ (Pre).toShores.Wi.Wd) ≫ ((Pre).toShores.sh b).S.matePassage.map =
    ((Pre).toShores.sh b).S.matePassage.map ≫ ((Pre).toShores.Wi.Wd ◁ (Vac) b)
  | false => cellVacL_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀
  | true => cellVacR_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀

/-- The vacuum of the probe of a shore at the cell as a map of the words of the cell. -/
abbrev cellProbeVacW (b : Bool) :
    @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P b)) (.letter (.P b)) :=
  InducedCategory.homMk ((Vac) b)

/-! ### The vacuum on the words with the projection letters -/

/-- **The vacuum of the probe of a shore at the cell on the words with the projection letters.** -/
abbrev cellVacE : ∀ b : Bool, ((ExtC).side b).probe.obj ⟶ ((ExtC).side b).probe.obj
  | false => ReadWords.inlHom (B' := PRC) ((VacW) false)
  | true => ReadWords.inlHom (B' := PRC) ((VacW) true)

/-- The vacuum on the words with the projection letters is a supported actual map. -/
theorem cellVacE_actual : ∀ b, (VacE) b ∈ (EActC).actual
  | false => ReadWords.extAct_inl _ _ _ _ _ _
      (cellProbeVac_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        false)
  | true => ReadWords.extAct_inl _ _ _ _ _ _
      (cellProbeVac_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        true)

/-- The vacuum on the words with the projection letters is idempotent. -/
theorem cellVacE_idem : ∀ b, (VacE) b ≫ (VacE) b = (VacE) b
  | false => by
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ (Vac) false ≫ 𝟙 _) ≫ (𝟙 _ ≫ (Vac) false ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) false ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact cellProbeVac_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false
  | true => by
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ (Vac) true ≫ 𝟙 _) ≫ (𝟙 _ ≫ (Vac) true ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) true ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact cellProbeVac_idem M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true

/-- The vacuum on the words with the projection letters is self-adjoint. -/
theorem cellVacE_adjoint : ∀ b, (EDagC).adjoint ((VacE) b) = (VacE) b
  | false => by
    apply InducedCategory.hom_ext
    change BimCat.adj (𝟙 _ ≫ (Vac) false ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) false ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact cellProbeVac_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false
  | true => by
    apply InducedCategory.hom_ext
    change BimCat.adj (𝟙 _ ≫ (Vac) true ≫ 𝟙 _) = 𝟙 _ ≫ (Vac) true ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact cellProbeVac_adjoint M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true

/-- **The vacuum is natural for the passage of the probe side of its shore through `W`.** -/
theorem cellVacE_toW : ∀ b, ObjNatural ((ExtC).side b).toW ((ExtC).side b).toW ((VacE) b)
  | false => ReadWords.objNatural_inl (B' := PRC)
      (p := ((Pre).toShores.shoreToWords false (ChAct)
        (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).chainPassage)
      (q := ((Pre).toShores.shoreToWords false (ChAct)
        (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).chainPassage)
      (InducedCategory.hom_ext (cellProbeVac_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false))
  | true => ReadWords.objNatural_inl (B' := PRC)
      (p := ((Pre).toShores.shoreToWords true (ChAct)
        (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).chainPassage)
      (q := ((Pre).toShores.shoreToWords true (ChAct)
        (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).chainPassage)
      (InducedCategory.hom_ext (cellProbeVac_chain M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true))

/-- **The vacuum is natural for the passage of the probe side of its shore through `Wᵛ`.** -/
theorem cellVacE_toWd : ∀ b, ObjNatural ((ExtC).side b).toWd ((ExtC).side b).toWd ((VacE) b)
  | false => ReadWords.objNatural_inl (B' := PRC)
      (p := ((Pre).toShores.shoreToWords false (ChAct)
        (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).matePassage)
      (q := ((Pre).toShores.shoreToWords false (ChAct)
        (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).matePassage)
      (InducedCategory.hom_ext (cellProbeVac_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ false))
  | true => ReadWords.objNatural_inl (B' := PRC)
      (p := ((Pre).toShores.shoreToWords true (ChAct)
        (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).matePassage)
      (q := ((Pre).toShores.shoreToWords true (ChAct)
        (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
          hw)).matePassage)
      (InducedCategory.hom_ext (cellProbeVac_mate M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR d l₀ r₀ true))

/-! ### The rows of the vacuum of each probe -/

/-- The size `s` of the vacuum block of each probe at the cell: of `D_L` at the left shore, of `D_R` at the mirror
shore. -/
def cellVacScale : Bool → ℕ
  | false => (M.leftVacuum d).s
  | true => (M.rightVacuum d).s

/-- The vacuum scales of the cell are positive. -/
theorem cellVacScale_pos : ∀ b, 0 < cellVacScale M d b
  | false => (M.leftVacuum d).s_pos
  | true => (M.rightVacuum d).s_pos

set_option maxHeartbeats 1000000 in
/-- **The vacuum of each probe fixes the unit of the probe**, on the words with the projection letters. -/
theorem cellVacE_unit : ∀ b, ((ExtC).side b).probe.unit ≫ (VacE) b = ((ExtC).side b).probe.unit
  | false => by
    have h := M.leftSide.probeVac_unit (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true r₀)
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _) = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact h
  | true => by
    have h := M.rightSide.probeVac_unit (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1
      pRv (M.outerFamily.sort_slotAt false l₀)
    apply InducedCategory.hom_ext
    change (𝟙 _ ≫ _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ _ ≫ 𝟙 _) = 𝟙 _ ≫ _ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact h

set_option maxHeartbeats 2600000 in
/-- **The exposed row of the vacuum of each probe** (Lemma 15.16): `μ^* (Π₀ ⊗ 1) μ = 1 / s`, on the words with the
projection letters. -/
theorem cellVacE_exposed : ∀ b, (EDagC).adjoint ((ExtC).side b).probe.mul ≫ ((VacE) b ▷ ((ExtC).side b).probe.obj) ≫
    ((ExtC).side b).probe.mul = ((cellVacScale M d b : ℂ))⁻¹ • 𝟙 _
  | false => by
    have h := M.leftSide.probeVac_exposed (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
      pLv (M.outerFamily.sort_slotAt true r₀)
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.dagger_adjoint_hom,
      ReadWords.smul_hom, InducedCategory.id_hom]
    change BimCat.adj ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) ≫ ((𝟙 _ ≫ _ ≫ 𝟙 _) ▷ _) ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) = _
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact h
  | true => by
    have h := M.rightSide.probeVac_exposed (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL
      pR1 pRv (M.outerFamily.sort_slotAt false l₀)
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.dagger_adjoint_hom,
      ReadWords.smul_hom, InducedCategory.id_hom]
    change BimCat.adj ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) ≫ ((𝟙 _ ≫ _ ≫ 𝟙 _) ▷ _) ≫ ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) = _
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact h

set_option maxHeartbeats 2600000 in
/-- **The vacuum row of the vacuum of each probe** (Lemmas 15.16 and 15.17): `μ^* (Π₀ ⊗ Π₀) μ = Π₀ / s`, on the
words with the projection letters. -/
theorem cellVacE_vacuum : ∀ b, (EDagC).adjoint ((ExtC).side b).probe.mul ≫ ((VacE) b ⊗ₘ (VacE) b) ≫
    ((ExtC).side b).probe.mul = ((cellVacScale M d b : ℂ))⁻¹ • (VacE) b
  | false => by
    have h := M.leftSide.probeVac_vacuum (M.leftVacuum d) O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1
      pLv (M.outerFamily.sort_slotAt true r₀)
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, ReadWords.dagger_adjoint_hom,
      ReadWords.smul_hom]
    change BimCat.adj ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) ≫ ((𝟙 _ ≫ _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ _ ≫ 𝟙 _)) ≫
      ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) = _ • (𝟙 _ ≫ _ ≫ 𝟙 _)
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact h
  | true => by
    have h := M.rightSide.probeVac_vacuum (M.rightVacuum d) O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL
      pR1 pRv (M.outerFamily.sort_slotAt false l₀)
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, ReadWords.dagger_adjoint_hom,
      ReadWords.smul_hom]
    change BimCat.adj ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) ≫ ((𝟙 _ ≫ _ ≫ 𝟙 _) ⊗ₘ (𝟙 _ ≫ _ ≫ 𝟙 _)) ≫
      ((𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ 𝟙 _) = _ • (𝟙 _ ≫ _ ≫ 𝟙 _)
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
    exact h

/-! ### The one-letter vacuum lifts at the cell -/

/-- The vacuum on the first power of the probe of a shore at the cell. -/
abbrev cellVacPow (b : Bool) : ((ExtC).side b).power 1 ⟶ ((ExtC).side b).power 1 :=
  (VacE) b ▷ 𝟙_ _

/-- The vacuum power projections are actual. -/
theorem cellVacPow_actual (b : Bool) : (VacPow) b ∈ (EActC).actual :=
  (EActC).whiskerRight_mem _
    (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

/-- The vacuum power projections are idempotent. -/
theorem cellVacPow_idem (b : Bool) : (VacPow) b ≫ (VacPow) b = (VacPow) b :=
  (comp_whiskerRight _ _ _).symm.trans (congrArg (fun f => f ▷ 𝟙_ _)
    (cellVacE_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))

/-- The vacuum power projections are self-adjoint. -/
theorem cellVacPow_adjoint (b : Bool) : (EDagC).adjoint ((VacPow) b) = (VacPow) b :=
  ((EDagC).adjoint_whiskerRight _ _).trans (congrArg (fun f => f ▷ 𝟙_ _)
    (cellVacE_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b))

/-- The vacuum on the first power of the probe passes the passages of the power through `W` and `Wᵛ`. -/
theorem cellVacPow_natural (b : Bool) :
    ∀ c, ObjNatural (((ExtC).side b).powerPassage c 1) (((ExtC).side b).powerPassage c 1) ((VacPow) b)
  | false => Detectors.ObjNatural.whiskerRight (Structure.Passage.ofUnit _)
      (cellVacE_toW M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
  | true => Detectors.ObjNatural.whiskerRight (Structure.Passage.ofUnit _)
      (cellVacE_toWd M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

/-- The splitting of the vacuum on the first power of the probe by its projection letter. -/
abbrev cellVacSplit (b : Bool) :=
  ReadWords.extSplit (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw a).iso)
    (fun a => (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      a).proj)
    ((VacPow) b)
    (cellVacPow_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellVacPow_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
    (cellVacPow_adjoint M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

set_option maxHeartbeats 300000 in
/-- The range projection of the splitting passes the passages of the first power of the probe. -/
theorem cellVacSplit_passes (b c : Bool) :
    (((EDagC).adjoint ((VSplit) b).incl ≫ ((VSplit) b).incl) ▷ (ExtC).letter c) ≫
        (((ExtC).side b).powerPassage c 1).map =
      (((ExtC).side b).powerPassage c 1).map ≫
        ((ExtC).letter c ◁ ((EDagC).adjoint ((VSplit) b).incl ≫ ((VSplit) b).incl)) := by
  rw [((VSplit) b).incl_proj]
  exact cellVacPow_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    b c

/-- **The one-letter vacuum lift of each probe at the cell** (Lemma 15.16 with `B` one letter and `P_B` the vacuum
projection; Lemma 15.17): the range of the vacuum on the first power of the probe, split by its projection letter. -/
def cellVacLift (b : Bool) : TotalZeroLift ((ExtC).side b) where
  n := 1
  range := ((VSplit) b).range
  incl := ((VSplit) b).incl
  incl_actual := ((VSplit) b).incl_actual
  incl_iso := ((VSplit) b).incl_iso
  passes := cellVacSplit_passes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw b

/-- **The projection of the one-letter vacuum lift is the vacuum of the probe.** -/
theorem cellVacLift_proj (b : Bool) : ((Lifts) b).proj = (VacPow) b :=
  ((VSplit) b).incl_proj

/-- **The projection of each vacuum lift at the cell fixes the tensor of units** (Section 15). -/
theorem cellLastLift_fix (b : Bool) :
    ((ExtC).side b).unitPow ((Lifts) b).n ≫ ((Lifts) b).proj = ((ExtC).side b).unitPow ((Lifts) b).n := by
  rw [cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b]
  exact Detectors.Alpha.unitPow_one_whiskerRight _
    (cellVacE_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

end SymPlGH.Evaluation.Odd.Record
