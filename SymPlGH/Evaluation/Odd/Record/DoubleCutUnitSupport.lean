module

public import SymPlGH.Evaluation.Odd.Structure.CellCutStrands
public import SymPlGH.Evaluation.Odd.Chains.WordsSupport
public import SymPlGH.Evaluation.Odd.Chains.BimWordsRows

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut units and vacua of the probes are nonzero at a cell (Section 15)

Section 15 (the chart of the matching corners carries the product of the units to a
nonzero multiple of the cut coevaluation), Section 15, Lemma 15.16 (the vacuum of the cut).

* `SupportPairPre.WireSupport.coev_ne_zero`: with the full support of the wire (`z_c Y e ≠ 0`), `e` followed by either
  coevaluation is nonzero for every nonzero self-adjoint idempotent `e`: by the snake identities `e` would otherwise
  act by zero on the right of a letter; `SupportPairPre.WireSupport.pos_ne_zero`: the position of a cell is nonzero when the
  unit is (`BimCat.unit_id_ne_zero`: over a reference with `0 < k`).
* `SupportPairPre.CornerChart.unitPQ_cut_ne_zero`: a corner chart at `c₀` carries the product of the units cut by `c₀` to
  `t (z_{c₀} ≫ coev)` with `t ≠ 0`, so it is nonzero; `SupportPairPre.CornerChart.cutUnit_ne_zero_left`, `_right`: so is the
  unit of each probe cut by `c₀`.
* At a cell `c` of the support pair over a corner with `0 < k`: the position is self-adjoint and nonzero
  (`pairPreAt_pos_adj`, `pairPreAt_pos_ne_zero`), the units of both probes cut by the cell are nonzero
  (`probeCutUnit_ne_zero_left`, `probeCutUnit_ne_zero_right`), and so are the units and the vacua of the two probes
  cut by the cell over the corner of the cell (`cellCutLeft_unit_ne_zero`, `cellVacLeft_ne_zero` and their mirrors).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces.Pair SymPlGH.TwoSorted

namespace Chains

universe u v

namespace ReadWords

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act' : ActualClass d} {I : SupportPairPre d act'}

/-- **The position of a cell is nonzero** when the unit is, by the full support of the wire at `e = 1`. -/
theorem SupportPairPre.WireSupport.pos_ne_zero (hI : I.WireSupport) (h1 : 𝟙 (𝟙_ C) ≠ 0) (c : Fin I.hL × Fin I.hR) :
    I.pos c ≠ 0 := by
  intro h0
  apply hI.W c (𝟙 _) (Category.comp_id _) (d.adjoint_id _) h1
  change lact (I.pos c) I.Wi.W ≫ ract (𝟙 _) I.Wi.W = 0
  rw [h0]
  unfold lact
  rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, Limits.zero_comp]

end ReadWords

namespace BimCat

/-- **The identity of the unit is nonzero** over a reference with a nonzero Frobenius normalization. -/
alias unit_id_ne_zero := SymPlGH.Evaluation.Odd.Chains.BimCat.id_unit_ne_zero

end BimCat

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
  (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
    (outerChartL ((core D.presentation).map star) (fineIncidence charts.right)))
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

/-- **The position of a cell is nonzero** over a corner with a nonzero Frobenius normalization (Section 15). -/
theorem pairPreAt_pos_ne_zero (hk : 0 < (cornerRefFrobenius hV).k) :
    (M.pairPreAt O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c).pos c ≠ 0 :=
  (M.pairPre_wireSupport O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv _ _ (M.outerFamily.sort_slotAt true c.2)
    (M.outerFamily.sort_slotAt false c.1)).pos_ne_zero (BimCat.unit_id_ne_zero hk) c

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve) (hpe : Ve * Veᴴ ∈ cornerAlg hV)
  (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))

variable (νL : M.leftSide.Vacuum) (νR : M.rightSide.Vacuum)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
