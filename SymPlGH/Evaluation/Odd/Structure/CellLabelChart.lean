module

public import SymPlGH.Evaluation.Odd.Structure.CellPairScalePos
public import SymPlGH.Evaluation.Odd.Fine.LabelOpening
public import SymPlGH.Evaluation.Odd.Fine.SeedCutIso

/-!
# The pair chart of the fine host on its labels at a cell (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17.

At a cell `c` of the support pair, with the opening `B` of the labels `D_R × D_L` of the fine host into
`F(D_R) ⊗ F(D_L)` (`cellLabelB`), the pair chart `L = E (ι B)` of the chart `ι` of the fine host on the pad `S` of the
cell (`cellLabelChart`):

* carries the product of the fine host on its labels, `(μ_(D_R) ⊗ μ_(D_L))(I ⊗ τ ⊗ I)` with the mixed exchange `τ` of
  the family, to `t⁻¹` times the composition of operators of `S` (`cellLabelChart_mul`), and its unit, the column of
  ones, to `t` times the identity (`cellLabelChart_unit`), `t = h_L^(-1/2) b^(1/2)`;
* is isometric up to `c = ‖z_c Vᴴ η‖²` (`cellLabelChart_iso`), and `c > 0` (`cellLabelScale_pos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace OddSupportPair.ShoreMatrices

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (pLv : CPass O.res V M.Lv)

/-- **The opening of the labels of the fine host** `y ↦ Φ⁻¹((Vᴴ η) ⊗ y)` into `F(D_R) ⊗ F(D_L)`. -/
abbrev cellLabelB :=
  labelOpening O.res M.DR M.DL hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)

/-- The opening of the labels carries the product of the fine host to the opened product. -/
theorem cellLabelB_mul :
    M.cellLabelB O hV hp pDL pDR *
        openedMul (coordinateCopy (C := pair.leftSupport))ᴴ (M.family.exchange false true).exchange
          (coordinateCopy (C := pair.rightSupport))ᴴ =
      flatMul (M.cellFineMul O hV hp pDL pDR) * (M.cellLabelB O hV hp pDL pDR ⊗ₖ M.cellLabelB O hV hp pDL pDR) :=
  labelOpening_mul O.res M.DR M.DL hV hp pDR pDL _ M.fineHostMul_hom _

/-- The opening of the labels carries the column of ones to the opened unit. -/
theorem cellLabelB_unit :
    M.cellLabelB O hV hp pDL pDR * onesCol (pair.leftSupport × pair.rightSupport) =
      Chains.BimCat.mat (M.cellFineUnit O hV hp pDL pDR) * refCol (cornerRefFrobenius hV) :=
  labelOpening_unit O.res M.DR M.DL hV hp pDR pDL _ M.fineHostUnit_hom (passesCarrier_unitC O.res hV hp)

/-- **The scale of the pair chart of the labels**: `‖z_c Vᴴ η‖²`. -/
abbrev cellLabelScale : ℝ :=
  ∑ i, Complex.normSq (((M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ) * (Vᴴ * O.res.unitCol)) i ())

/-- The opening of the labels, cut by the position of the cell, is isometric up to `‖z_c Vᴴ η‖²`. -/
theorem cellLabelB_cutIso :
    (M.cellLabelB O hV hp pDL pDR)ᴴ *
        Chains.BimCat.mat (unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
          (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL)) * M.cellLabelB O hV hp pDL pDR =
      ((M.cellLabelScale O hV c : ℝ) : ℂ) • 1 := by
  have h := labelSeedCut_iso O.res hV hp pDR pDL (passesCarrier_tensor O.res hV hp _ _ pDR pDL)
    (Vᴴ * O.res.unitCol) (M.cellPos O hV c) (M.cellPos_central O hV c)
  rw [labelSeedCut_scalar_eq _ _ (congrArg Subtype.val (M.cellPos_mul_self O hV c))
    (congrArg Subtype.val (M.cellPos_star O hV c))] at h
  exact h

/-- **The pair chart of the fine host on its labels at the cell**: `E (ι B)`. -/
abbrev cellLabelChart :=
  M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c (M.cellLabelB O hV hp pDL pDR)

include pLv in
/-- **The pair chart of the labels carries the product of the fine host** to `t⁻¹` times the composition. -/
theorem cellLabelChart_mul (a b : Matrix (pair.leftSupport × pair.rightSupport) Unit ℂ) :
    vecOp (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c *
        (frobeniusLeftAction (openedMul (coordinateCopy (C := pair.leftSupport))ᴴ
          (M.family.exchange false true).exchange (coordinateCopy (C := pair.rightSupport))ᴴ) a * b)) =
      (cellPairScale (q := q) (pair := pair))⁻¹ •
        (vecOp (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c * a) *
          vecOp (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c * b)) :=
  M.cellPairChartL_mul O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv _ (M.cellLabelB_mul O hV hp pDL pDR) a b

/-- **The pair chart of the labels carries the unit of the fine host** to `t` times the identity. -/
theorem cellLabelChart_unit :
    vecOp (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c *
        onesCol (pair.leftSupport × pair.rightSupport)) = cellPairScale (q := q) (pair := pair) • 1 :=
  M.cellPairChartL_unit O hV hp pDL pDR pAL pR1 pRv pAR pL1 c _ (M.cellLabelB_unit O hV hp pDL pDR)

include pLv in
/-- **The pair chart of the labels is isometric up to `‖z_c Vᴴ η‖²`.** -/
theorem cellLabelChart_iso :
    (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c)ᴴ * M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c =
      ((M.cellLabelScale O hV c : ℝ) : ℂ) • 1 :=
  M.cellPairChartL_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv _ (M.cellLabelB_cutIso O hV hp pDL pDR c)

include hp pDL pDR pAL pR1 pRv pAR pL1 pLv in
/-- **The scale of the pair chart of the labels is positive** over a corner of positive rank. -/
theorem cellLabelScale_pos (hk : 0 < (cornerRefFrobenius hV).k) : 0 < M.cellLabelScale O hV c :=
  M.cellPairChartL_scale_pos O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk _ (M.cellLabelB_unit O hV hp pDL pDR)
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (M.cellLabelB_cutIso O hV hp pDL pDR c)

include M in
/-- The two scales of the pair chart of the labels multiply to one. -/
theorem cellPairScale_inv_mul :
    (cellPairScale (q := q) (pair := pair))⁻¹ * cellPairScale (q := q) (pair := pair) = 1 :=
  inv_mul_cancel₀ (cellPairScale_ne M)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
