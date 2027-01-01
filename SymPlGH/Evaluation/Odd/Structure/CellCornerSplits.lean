module

public import SymPlGH.Evaluation.Odd.Structure.CellCutStrands
public import SymPlGH.Evaluation.Odd.Chains.PositionCommute
public import SymPlGH.Evaluation.Odd.Chains.ChartData
public import SymPlGH.Evaluation.Odd.Chains.ProbeCornerMap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The central corners of the S-host algebras and of the corners `D` at a cell (Section 15)

Lemma 15.16 (`D = p calA`, `eP = Pe = e calA`, `C_0 := e F(τ)`).

At a shore, for the data of `probeFineIso` at the S-host of a slot:

* `ShoreSide.probeCorner_vac`: the corner map `κ : P → calA` of the descended probe intertwines the descended vacuum of
  the probe with the opened vacuum of `calA`, `κ F(P₀) = (descend vacCut) κ` (`probeCorner_cut`, with `vacCut_hostComm`
  and the cut of `F(P₀)` read on the corner isometry `k`).

At a cell `c` of the support pair, with a corner `Ve` of the reference whose position is the product `e = z^L z^R` of
the
two slot positions of the cell (`cornerPosition_eq_cellPos`), for the S-hosts of the two shores at the slots of the
cell:

* `posCommutes_calA_left`, `posCommutes_calA_right`: `e` acts equally on both sides of the algebra `calA` of each
  S-host, its two factors being a position of the other code (`leftPosS_calA`, `otherPos_calA`) and the position of
  the shore (`ShoreHost.hpA`); `posCommutes_D_left`, `posCommutes_D_right`: the same on the corner `D = p calA`, the
  range of the corner isometry `k` (`unitCommutes_of_split`); `cellCommutes_calA_left`, …: the same for the position of
  the corner of `Ve`;
* `cellSplitCalALeft`, `cellSplitCalARight`, `cellSplitDLeft`, `cellSplitDRight`: the central corners `e calA` and
  `e D` cut by the position of the cell, the ranges of their inclusions being the left actions of `e`
  (`cellSplitCalALeft_range`, …, from `cornerCutι_range`);
* `cellPos_shorePos_left`, `cellPos_shorePos_right`: the position of the cell lies below the position of each shore,
  `p e = e`.

These are the corners `SD`, `SZ`, their ranges and the inequality `p e = e` of `probeFineIso` and `probeFineIncl` at
the cell, with `SP` the central corners `cellSplitLeft`, `cellSplitRight` of the probes (`SupportPairPre.pos` at the cell is
`z^L z^R` by definition), and the central corners `SA`, `SD` of the two algebras `calA` and `calD = F(D_R)` at `e` of
the
cut twist of the two shores.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted

/-! ### The corner map intertwines the two vacua of a shore -/

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ} (σ : ShoreSide F e pt q) (ν : σ.Vacuum) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (i : Fin (O.n + 2)) (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W)
  (pWv : CPass O.res V σ.Wv) (hi : O.sort i = e σ.s)

end ShoreSide

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL) (pAR : CPass O.res V M.AR)
  (pL1 : CPass O.res V M.L1) (pLv : CPass O.res V M.Lv) (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve) (hpe : Ve * Veᴴ ∈ cornerAlg hV)
  (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))

include hVz in
/-- **The position of the corner of `Ve` is the product of the two slot positions of the cell.** -/
theorem cornerPosition_eq_cellPos :
    BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe = M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2 := by
  have h : Supported.pA hpe = M.cellPos O hV c := Subtype.ext hVz
  change BimCat.centralUnit (Supported.pA hpe) _ = M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2
  rw [M.leftPosS_comp_rightPosS O hV c]
  apply BimCat.mat_injective
  rw [BimCat.mat_centralUnit, BimCat.mat_centralUnit, h]

/-! ### The left shore -/

/-- **The position of the cell acts equally on both sides of the algebra of the S-host of the left shore.** -/
theorem posCommutes_calA_left :
    UnitCommutes (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
      (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true c.2)).cA.obj :=
  unitCommutes_comp_of (M.leftPosS_calA O hV hp pDL c.1)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).hpA

/-- **The position of the cell acts equally on both sides of the corner `D` of the left shore.** -/
theorem posCommutes_D_left :
    UnitCommutes (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
      (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true c.2)).corner.DF.obj :=
  unitCommutes_of_split
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).k
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).kiso
    (M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv c)

include hVz in
/-- The corner position of the cell commutes with the algebra of the left S-host. -/
theorem cellCommutes_calA_left :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true c.2)).cA.obj := by
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz]
  exact M.posCommutes_calA_left O hV hp pDL pAR pL1 pLv c

include hVz in
/-- The corner position of the cell commutes with the corner `D` of the left S-host. -/
theorem cellCommutes_D_left :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true c.2)).corner.DF.obj := by
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz]
  exact M.posCommutes_D_left O hV hp pDL pAR pL1 pLv c

/-- **The central corner `e calA` of the S-host algebra of the left shore at the cell.** -/
abbrev cellSplitCalALeft :
    CentralSplit (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).cA :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).cA
    (M.cellCommutes_calA_left O hV hp pDL pAR pL1 pLv c hVe hpe hVz)

/-- **The central corner `e D` of the corner `D` of the left shore at the cell.** -/
abbrev cellSplitDLeft :
    CentralSplit (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).corner.DF :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).corner.DF
    (M.cellCommutes_D_left O hV hp pDL pAR pL1 pLv c hVe hpe hVz)

include hVz in
/-- The range of the inclusion of `e calA` is the left action of the position of the cell. -/
theorem cellSplitCalALeft_range :
    BimCat.adj (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j ≫
        (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
        (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true c.2)).cA.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).cA
    (M.cellCommutes_calA_left O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz] at h
  exact h

include hVz in
/-- The range of the inclusion of `e D` is the left action of the position of the cell. -/
theorem cellSplitDLeft_range :
    BimCat.adj (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j ≫
        (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
        (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true c.2)).corner.DF.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).corner.DF
    (M.cellCommutes_D_left O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz] at h
  exact h

/-- **The position of the cell lies below the position of the left shore**: `p e = e`, with `p = z^R` the right
position of the slot of the cell. -/
theorem cellPos_shorePos_left :
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
        (M.outerFamily.sort_slotAt true c.2)).p ≫ (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) =
      M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2 := by
  show M.rightPosS O hV c.2 ≫ (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) =
    M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2
  rw [← Category.assoc, Chains.ChainData.unit_scalar_comm (M.rightPosS O hV c.2) (M.leftPosS O hV c.1),
    Category.assoc, M.rightPosS_comp O hV c.2 c.2]
  simp

/-! ### The mirror shore -/

/-- **The position of the cell acts equally on both sides of the algebra of the S-host of the mirror shore.** -/
theorem posCommutes_calA_right :
    UnitCommutes (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
      (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false c.1)).cA.obj :=
  unitCommutes_comp_of
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).hpA
    (M.rightSide.otherPos_calA O hV hp pDR (M.outerFamily.slotAt O.sort true c.2))

/-- **The position of the cell acts equally on both sides of the corner `D` of the mirror shore.** -/
theorem posCommutes_D_right :
    UnitCommutes (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
      (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false c.1)).corner.DF.obj :=
  unitCommutes_of_split
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).k
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).kiso
    (M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv c)

include hVz in
/-- The corner position of the cell commutes with the algebra of the right S-host. -/
theorem cellCommutes_calA_right :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false c.1)).cA.obj := by
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz]
  exact M.posCommutes_calA_right O hV hp pDR pAL pR1 pRv c

include hVz in
/-- The corner position of the cell commutes with the corner `D` of the right S-host. -/
theorem cellCommutes_D_right :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false c.1)).corner.DF.obj := by
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz]
  exact M.posCommutes_D_right O hV hp pDR pAL pR1 pRv c

/-- **The central corner `e calD` of the S-host algebra of the mirror shore at the cell.** -/
abbrev cellSplitCalARight :
    CentralSplit (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).cA :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).cA
    (M.cellCommutes_calA_right O hV hp pDR pAL pR1 pRv c hVe hpe hVz)

/-- **The central corner `e D` of the corner `D` of the mirror shore at the cell.** -/
abbrev cellSplitDRight :
    CentralSplit (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).corner.DF :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).corner.DF
    (M.cellCommutes_D_right O hV hp pDR pAL pR1 pRv c hVe hpe hVz)

include hVz in
/-- The range of the corner split of the right S-host algebra at a cell is the left action of the
    cell position. -/
theorem cellSplitCalARight_range :
    BimCat.adj (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j ≫
        (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
        (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false c.1)).cA.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).cA
    (M.cellCommutes_calA_right O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz] at h
  exact h

include hVz in
/-- The range of the corner split of the right corner `D` at a cell is the left action of the cell
    position. -/
theorem cellSplitDRight_range :
    BimCat.adj (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j ≫
        (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j =
      Chains.unitLeft (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2)
        (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false c.1)).corner.DF.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).corner.DF
    (M.cellCommutes_D_right O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
  rw [M.cornerPosition_eq_cellPos O hV c hVe hpe hVz] at h
  exact h

/-- **The position of the cell lies below the position of the mirror shore**: `p e = e`, with `p = z^L` the left
position of the slot of the cell. -/
theorem cellPos_shorePos_right :
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
        (M.outerFamily.sort_slotAt false c.1)).p ≫ (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) =
      M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2 := by
  show M.leftPosS O hV c.1 ≫ (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) =
    M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2
  rw [← Category.assoc, M.leftPosS_comp O hV c.1 c.1]
  simp

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
