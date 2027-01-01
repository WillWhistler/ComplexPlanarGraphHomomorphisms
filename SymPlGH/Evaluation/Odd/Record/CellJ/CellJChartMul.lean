module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChart
public import SymPlGH.Evaluation.Odd.Fine.TwistedMulMap
public import SymPlGH.Evaluation.Odd.Fine.CarrierHostProd
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPairMid
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters of the cell is multiplicative (Lemma 15.16)

Lemma 15.16, Section 15 (the `e`-corner of the joint crossing is
`e F(τ)`), Section 15 (`C := S Sᵛ` is the fine host with its product).

At the cell of the last pair of slots, with the corner data of the joint crossing:

* `cellCornerQ_mul`, `cellCornerP_mul`: the corners of the two probes carry their products to those of the corners;
* `cellCross_corner`: the joint crossing, read on the corners, is the crossing `τ` of the corners;
* `cellTau_split`: the splittings of the corners into `F(D_R)`, `F(D_L)` carry `τ` to the opened mixed exchange;
* `cellFineMul_eq_twist`: the opened product of the fine host is the twisted product of `calD`, `calA` through the
  opened mixed exchange;
* `cellJHostChart_mul`: **the chart of the host letters on the pad carries the twisted product of the host to the
  product of the pad algebra** `S.dualEnd (h_L^(-1/2) b^(1/2))`.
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
open scoped Kronecker


without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.JC

without_info_trees
open scoped Notation.PT

without_info_trees
open scoped Notation.ReadC

without_info_trees
open scoped RNatCell.Notation.EposC

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped RNatCell.Notation.SplR

without_info_trees
open scoped RNatCell.Notation.SplL

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CAR" => (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv
  (M.outerFamily.sort_slotAt false l₀)).cA

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CAL" => (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv
  (M.outerFamily.sort_slotAt true r₀)).cA

without_info_trees
open scoped Notation.OPR

without_info_trees
open scoped Notation.OPL

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PadC" => M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "CutC" => BimCat.adj ((JC).iB ⊗ₘ (JC).iA)

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "SplJ" => ((SplR).j ⊗ₘ (SplL).j)

without_info_trees
open scoped Notation.MuC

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


/-- **The corner of the right probe carries its product to that of the corner.** -/
theorem cellCornerQ_mul :
    (ExtC).Q.mul.hom ≫ BimCat.adj (JC).iB = (BimCat.adj (JC).iB ⊗ₘ BimCat.adj (JC).iB) ≫ (JC).B.mul :=
  corner_adj_mul (D := BimCat.bimMonoidalDagger) (JC).iB (JC).iB_iso (JC).iB_range
    (by have h := congrArg InducedCategory.Hom.hom (JC).e_Q; exact h) (JC).iB_mul

/-- **The corner of the left probe carries its product to that of the corner.** -/
theorem cellCornerP_mul :
    (ExtC).P.mul.hom ≫ BimCat.adj (JC).iA = (BimCat.adj (JC).iA ⊗ₘ BimCat.adj (JC).iA) ≫ (JC).A.mul :=
  corner_adj_mul (D := BimCat.bimMonoidalDagger) (JC).iA (JC).iA_iso (JC).iA_range
    (by have h := congrArg InducedCategory.Hom.hom (JC).e_P; exact h) (JC).iA_mul

/-- **The joint crossing, read on the corners, is the crossing of the corners** (Section 15). -/
theorem cellCross_corner :
    (CrossE).hom ≫ (BimCat.adj (JC).iB ⊗ₘ BimCat.adj (JC).iA) =
      (BimCat.adj (JC).iA ⊗ₘ BimCat.adj (JC).iB) ≫ (JC).τ :=
  cross_corner_adj (D := BimCat.bimMonoidalDagger)
    (by have h := congrArg InducedCategory.Hom.hom (JC).e_idem; exact h)
    (JC).iA (JC).iB (JC).τ (CrossE).hom (JC).iA_iso (JC).iA_range (JC).iB_iso (JC).iB_range
    (by have h := congrArg InducedCategory.Hom.hom (JC).e_Q; exact h)
    (by have h := congrArg InducedCategory.Hom.hom (JC).crossing_lact; exact h)

/-- The position of the cell is idempotent. -/
theorem cellEpos_idem : (EposC) ≫ (EposC) = EposC :=
  SymPlGH.Evaluation.Odd.Record.cellPos_idem' ..

/-- **The splittings of the corners carry the crossing of the corners to the opened mixed exchange.** -/
theorem cellTau_split :
    cellTau M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ≫ ((SplR).j ⊗ₘ (SplL).j) =
      ((SplL).j ⊗ₘ (SplR).j) ≫ M.shoreTwist O hV hp pDL pDR :=
  cutTwist_j (D := BimCat.bimMonoidalDagger)
    (tensor_cut_comm (cellEpos_idem M O hV l₀ r₀)
      (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv (l₀, r₀))
      (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv (l₀, r₀))
      (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
      (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz) _)

/-- The product of `calD = F(D_R)` is the opened product of its carrier. -/
theorem cellCAR_mul : (CAR).mul = openedCarrierProd M.DR (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) pDR
    (PT pDR pDR) :=
  letterMul_eq O.res M.DR coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) (hom_onesCol M.DR M.DR_rowUnit) pDR
    (PT pDR pDR)

/-- The product of `calA = F(D_L)` is the opened product of its carrier. -/
theorem cellCAL_mul : (CAL).mul = openedCarrierProd M.DL (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) pDL
    (PT pDL pDL) :=
  letterMul_eq O.res M.DL coordinateCopy_specialDaggerFrobenius hV hp
    (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) (hom_onesCol M.DL M.DL_rowUnit) pDL
    (PT pDL pDL)

/-- **The opened product of the fine host is the twisted product of `calD` and `calA` through the opened mixed
exchange** (Lemma 15.16), the products of the carriers opened. -/
theorem cellFineMul_eq_twist :
    M.cellFineMul O hV hp pDL pDR =
      twist (FO O.res hV hp M.DR pDR) (FO O.res hV hp M.DL pDL) (M.shoreTwist O hV hp pDL pDR) ≫
        (openedCarrierProd M.DR (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) pDR
          (PT pDR pDR) ⊗ₘ
        openedCarrierProd M.DL (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) pDL
          (PT pDL pDL)) := by
  have h := carrierMul_eq_hostProd (R := O.res) (hV := hV) (hp := hp)
    (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic)
    M.mixed_hom (shostPasses_of O.res hV hp M.DR M.DL pDR pDL) M.fineHostMul_hom
    (PT (PT pDR pDR) (PT pDL pDL))
    (PT pDR (PT pDR (PT pDL pDL)))
    (PT pDR (PT pDL (PT pDR pDL)))
    (PT (PT pDR pDL) (PT pDR pDL))
    (PT pDR (PT (PT pDR pDL) pDL))
    (PT pDR (PT (PT pDL pDR) pDL))
    (openedMul_copy_eq_chain _)
  have h2 := hostProd_eq_twist
    (openedCarrierProd M.DR (Carrier.hom_copy_of_carrierMagic M.DR M.DR_magic) pDR
      (PT pDR pDR))
    (openedCarrierProd M.DL (Carrier.hom_copy_of_carrierMagic M.DL M.DL_magic) pDL
      (PT pDL pDL)) (M.shoreTwist O hV hp pDL pDR)
  rw [← h2]
  unfold OddSupportPair.ShoreMatrices.cellFineMul
  rw [reassoc_of% h]
  have hc : ∀ {X Y : BimCat (cornerRefFrobenius hV)} (φ : X ≅ Y),
      (φ.hom ⊗ₘ φ.hom) ≫ (φ.inv ▷ Y) ≫ (X ◁ φ.inv) = 𝟙 _ := fun φ => by
    rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      MonoidalCategory.id_tensorHom_id]
  simp only [Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% (hc _)]

/-- The splitting of the right corner carries the product of the corner to the opened product of `D_R`. -/
theorem cellSplR_mul : (JC).B.mul ≫ (SplR).j = ((SplR).j ⊗ₘ (SplR).j) ≫ OPR :=
  (CentralSplit.j_mul (D := BimCat.bimMonoidalDagger) (SplR)).symm.trans
    (congrArg (((SplR).j ⊗ₘ (SplR).j) ≫ ·) (cellCAR_mul M O hV hp pAL pR1 pRv pDR l₀))

/-- The splitting of the left corner carries the product of the corner to the opened product of `D_L`. -/
theorem cellSplL_mul : (JC).A.mul ≫ (SplL).j = ((SplL).j ⊗ₘ (SplL).j) ≫ OPL :=
  (CentralSplit.j_mul (D := BimCat.bimMonoidalDagger) (SplL)).symm.trans
    (congrArg (((SplL).j ⊗ₘ (SplL).j) ≫ ·) (cellCAL_mul M O hV hp pDL pAR pL1 pLv r₀))

/-- The twisted product of the host, read in the bimodules. -/
theorem cellMuC_hom : (MuC).hom = twist (Words.real (ReadC) (ExtC).Q.obj) (Words.real (ReadC) (ExtC).P.obj)
    (CrossE).hom ≫ ((ExtC).Q.mul.hom ⊗ₘ (ExtC).P.mul.hom) := rfl

set_option maxHeartbeats 800000 in
/-- **The chart of the host letters on the pad is multiplicative** (Lemma 15.16): it carries the twisted
product of the host `C = Q P` to the product of the pad algebra `S.dualEnd (h_L^(-1/2) b^(1/2))`. -/
theorem cellJHostChart_mul :
    (cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz ⊗ₘ cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
          hVe hpe hVz) ≫
        (BimCat.cutEnd (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
          (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
            chartUnitScale (Fin q) pair.leftSupport)).mul =
      (MuC).hom ≫ cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw hVe hpe hVz := by
  have s1 : (twist (Words.real (ReadC) (ExtC).Q.obj) (Words.real (ReadC) (ExtC).P.obj)
      (CrossE).hom ≫ ((ExtC).Q.mul.hom ⊗ₘ (ExtC).P.mul.hom)) ≫ (CutC) =
      ((CutC) ⊗ₘ (CutC)) ≫ (twist (JC).B.obj (JC).A.obj (JC).τ ≫
      ((JC).B.mul ⊗ₘ (JC).A.mul)) := by
    have h := twist_mul_map (ExtC).Q.mul.hom (ExtC).P.mul.hom (JC).B.mul (JC).A.mul (CrossE).hom (JC).τ
      (BimCat.adj (JC).iB) (BimCat.adj (JC).iA)
      (cellCornerQ_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
      (cellCornerP_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
      (cellCross_corner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
    rw [BimCat.adj_tensorHom_bim]
    exact h
  have s2 : (twist (JC).B.obj (JC).A.obj (JC).τ ≫ ((JC).B.mul ⊗ₘ (JC).A.mul)) ≫ (SplJ) =
      ((SplJ) ⊗ₘ (SplJ)) ≫ (twist (FO O.res hV hp M.DR pDR) (FO O.res hV hp M.DL pDL)
        (M.shoreTwist O hV hp pDL pDR) ≫ ((OPR) ⊗ₘ (OPL))) := by
    have h := twist_mul_map (JC).B.mul (JC).A.mul (OPR) (OPL) (JC).τ (M.shoreTwist O hV hp pDL pDR) (SplR).j (SplL).j
      (cellSplR_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
      (cellSplL_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
      (cellTau_split M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    exact h
  have s3 := (cellFineMul_eq_twist M O hV hp pDL pDR).symm
  have s4 := M.cellPadChart_mul O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀) pLv
  have e := chart_mul_of_steps s1 s2 s3 s4
  rw [cellMuC_hom]
  exact e

namespace RNatCell


without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.CrossEY

without_info_trees
open scoped Notation.MuCY

without_info_trees
open scoped Notation.Pair3Y

without_info_trees
open scoped Notation.JRgY

without_info_trees
open scoped Notation.RawY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The chart of the host letters on the pad is multiplicative at the cell** (`cellJHostChart_mul` at the corner
data of the cell): it carries the twisted product `m_C` of the host to the product of the pad algebra. -/
theorem jHostChart_mul :
    (Y.jHostChart ⊗ₘ Y.jHostChart) ≫
        (BimCat.cutEnd (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
          (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
          (carrierData Y.O.res Y.M.L1 (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.L1)).letter
          (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
          (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
          (hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) *
            chartUnitScale (Fin q) pair.leftSupport)).mul =
      (MuCY).hom ≫ Y.jHostChart := by
  have h := cellJHostChart_mul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
