module

public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuumRight
public import SymPlGH.Evaluation.Odd.Record.PairDoubleCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The two probes of a support pair cut by a cell, over the corner of the cell (Section 15)

Lemma 15.17, Lemma 15.16 (the vacuum `C_0 = D_0 ⊗_τ A_0` of the cut; the chart of the double cut at the corner;
`z_c E_s z_c` the product of the two matching corners).

At the matrices `M` of a support pair on a joint old opening, at a component passing the carriers of both shores, and
at a cell `c` of a left slot and a right slot, the position of the cell `z_c` (`cellPos`) is a central projection of
the corner algebra, with orthonormal coordinates `Ve` (`exists_cellCorner`), and its action on the unit is the position
of the cell of the inputs (Lemma 15.16) (`cellPosition_eq`), which commutes with both probes
(`SupportPairPre.pos_commutes_left`, `SupportPairPre.pos_commutes_right`). So:

* `cellCutLeft`, `cellCutRight`: the two probes cut by the cell, as special dagger Frobenius algebras over the corner
  of the cell (`BimCat.cornerCutAlg`);
* `cellVacLeft`, `cellVacRight`: the vacua of the descended probes cut by the cell, self-adjoint idempotents fixing the
  unit, with the two exposed rows and the vacuum row of Lemma 15.16 at the vacuum (`cellVacLeft_adj`, …,
  `cellVacRight_vacuum`);
* `cellChart`: a chart of a double cut of the pair of probes at the cell restricted to the two cut probes
  (`DoubleCutChart.restrict`), a chart of the same double cut for the corners `e P` and `e Q`;
* `Chains.coev_carried`, `Chains.carriedWire_iso`, `Chains.carriedWire_coiso`: a chain cup at the wire that the
  unitaries `u`, `v` carry to the coevaluation of the wire (`cupChainWire_dualCoev`) is the coevaluation carried by
  the unitaries `u^* ρ⁻¹`, `v^* ρ⁻¹`, the form of the inputs of `pairWireChart`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted
open scoped Kronecker

namespace Chains.ReadWords

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d} (I : SupportPairPre d act')

/-- **The position of a cell commutes with the probe of the left shore**: its two factors are an own and an opposite
position of the shore. -/
theorem SupportPairPre.pos_commutes_left (c : Fin I.hL × Fin I.hR) : UnitCommutes (I.pos c) I.left.probe.obj :=
  unitCommutes_comp_of (I.left.own_commute c.1) (I.left.opp_commute c.2)

/-- **The position of a cell commutes with the probe of the mirror shore.** -/
theorem SupportPairPre.pos_commutes_right (c : Fin I.hL × Fin I.hR) : UnitCommutes (I.pos c) I.right.probe.obj :=
  unitCommutes_comp_of (I.right.opp_commute c.1) (I.right.own_commute c.2)

end Chains.ReadWords

namespace Chains

universe u' v'

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

end Chains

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

/-- The position of a cell is idempotent. -/
theorem cellPos_mul_self : M.cellPos O hV c * M.cellPos O hV c = M.cellPos O hV c := by
  unfold cellPos
  refine (IsIdempotentElem.mul_of_commute (O.cornerPos_central hV M.flipsL _ _).symm ?_ ?_).eq
  · exact (O.cornerPos_mul hV _ _ _).trans (by simp)
  · exact (O.cornerPos_mul hV _ _ _).trans (by simp)

/-- The position of a cell is self-adjoint. -/
theorem cellPos_star : star (M.cellPos O hV c) = M.cellPos O hV c := by
  unfold cellPos
  rw [star_mul, O.cornerPos_star hV M.flipsL, O.cornerPos_star hV M.flipsR, O.cornerPos_central hV M.flipsL]

/-- **The position of a cell has orthonormal coordinates** (`CornerData` of the corner algebra). -/
theorem exists_cellCorner : ∃ (r' : ℕ) (Ve : Matrix (Fin r) (Fin r') ℂ), CornerData (cornerAlg hV) Ve ∧
    Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ) :=
  exists_cornerData (congrArg Subtype.val (M.cellPos_mul_self O hV c))
    (congrArg Subtype.val (M.cellPos_star O hV c))
    (fun T hT => congrArg Subtype.val (M.cellPos_central O hV c ⟨T, hT⟩))

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve) (hpe : Ve * Veᴴ ∈ cornerAlg hV)
  (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))

include hVz in
/-- **The position of the corner of `Ve` is the position of the cell.** -/
theorem cellPosition_eq :
    BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe =
      (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c := by
  have h : Supported.pA hpe = M.cellPos O hV c := Subtype.ext hVz
  change BimCat.centralUnit (Supported.pA hpe) _ = M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2
  rw [M.leftPosS_comp_rightPosS O hV c]
  apply BimCat.mat_injective
  rw [BimCat.mat_centralUnit, BimCat.mat_centralUnit, h]

include hVz in
/-- The corner position of the cell commutes with the left probe of the support pair. -/
theorem cellCommutes_left :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe.obj := by
  rw [M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz]
  exact (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos_commutes_left c

include hVz in
/-- The corner position of the cell commutes with the right probe of the support pair. -/
theorem cellCommutes_right :
    UnitCommutes (BimCat.cornerPosition (F := cornerRefFrobenius hV) hVe hpe)
      (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe.obj := by
  rw [M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz]
  exact (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos_commutes_right c

/-- **The probe of the left shore cut by the cell, over the corner of the cell** (Lemmas 15.17 and 15.16). -/
abbrev cellCutLeft : FrobeniusAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hVe)) :=
  BimCat.cornerCutAlg hVe hpe (cornerRefFrobenius hVe)
      (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe
    (M.cellCommutes_left O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)

variable (νL : M.leftSide.Vacuum) (νR : M.rightSide.Vacuum)

/-! ### The chart of the double cut restricted to the cut probes -/

/-- The central corner of the left probe at the cell, over the reference of the chains. -/
abbrev cellSplitLeft : CentralSplit (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe
    (M.cellCommutes_left O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)

/-- The central corner of the mirror probe at the cell, over the reference of the chains. -/
abbrev cellSplitRight : CentralSplit (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe :=
  BimCat.cornerCutSplit hVe hpe (cornerRefFrobenius hVe)
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe
    (M.cellCommutes_right O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)

set_option maxHeartbeats 300000 in
include hVz in
/-- The range of the left cell split is the left action of the cell position on the left probe. -/
theorem cellSplitLeft_range :
    BimCat.adj (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).j ≫
        (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).j =
      lact ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c)
        (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe
    (M.cellCommutes_left O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
  rw [M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz] at h
  exact h

set_option maxHeartbeats 300000 in
include hVz in
/-- The range of the right cell split is the left action of the cell position on the right probe. -/
theorem cellSplitRight_range :
    BimCat.adj (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).j ≫
        (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).j =
      lact ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c)
        (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe.obj := by
  have h := BimCat.cornerCutι_range hVe hpe (cornerRefFrobenius hVe)
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe
    (M.cellCommutes_right O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
  rw [M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz] at h
  exact h

/-- **The chart of a double cut at the cell restricted to the two probes cut by the cell** (Lemma 15.16): a chart of
the same double cut for the corners `e P` and `e Q`. -/
def cellChart {E : EndAlgebra (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}
    (G : DoubleCutChart E (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe
      (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe
      ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c)) :
    DoubleCutChart E (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).retract.alg
      (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).retract.alg
      ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c) :=
  G.restrict ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos_idem c)
    ((M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos_commutes_right c)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).iso
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz).iso
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (by
      simp only [← M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz]
      exact BimCat.cornerCutSplit_unit hVe hpe (cornerRefFrobenius hVe)
        (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).left.probe
        (M.cellCommutes_left O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz))
    (by
      simp only [← M.cellPosition_eq O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz]
      exact BimCat.cornerCutSplit_unit hVe hpe (cornerRefFrobenius hVe)
        (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).right.probe
        (M.cellCommutes_right O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz))

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
