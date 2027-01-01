module

public import SymPlGH.Evaluation.Odd.Structure.CellPadChart
public import SymPlGH.Evaluation.Odd.Fine.PairChartOfHost

/-!
# The pair chart of the fine host at a cell (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17
(the pad `S = eF_A(V)` of the matching cut).

For a label algebra `(m, η)` and a map `B` of its labels into the coordinates of the opened fine host
`F(D_R) ⊗ F(D_L)` carrying `m` and `η` to the opened product and unit (the opening of the labels), the pair chart
`L = E (ι B)` of the chart `ι` of the fine host on the pad of the cell (`cellPairChartL`):

* carries the product of the label algebra to `s` times the composition of operators of the pad, `s = (α b^(1/2))⁻¹`
  (`cellPairChartL_mul`), and its unit to `t = α b^(1/2)` times the identity (`cellPairChartL_unit`), `s t = 1`;
* is isometric up to the scalar of `B` on the cut by the position of the cell (`cellPairChartL_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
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
  {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (B : Matrix (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL).bim.ι Lab ℂ)

/-- The scale `t = h_L^(-1/2) b^(1/2)` of the unit of the pair chart of a cell. -/
abbrev cellPairScale : ℂ :=
  hadamardClassScale (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) * chartUnitScale (Fin q) pair.leftSupport

include M in
/-- The cell pair scale is nonzero. -/
theorem cellPairScale_ne : cellPairScale (q := q) (pair := pair) ≠ 0 := by
  have : Nonempty (Fin (Fintype.card (Fin q) / pair.rightSupport.card)) := ⟨charts.right.referenceClass⟩
  exact mul_ne_zero (hadamardClassScale_ne_zero' _) M.rightSide.scale_ne

/-- **The pair chart of the fine host at a cell** (Lemma 15.16): `E (ι B)` in the Kronecker coordinates of
the pad `S ⊗ S`. -/
abbrev cellPairChartL :=
  pairChartOfHost (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
    (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c))
    (M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c) B

include pLv in
/-- **The pair chart of the fine host carries the product of the labels** to `s` times the composition of operators
of the pad, for a label map carrying the label product to the opened product of the fine host. -/
theorem cellPairChartL_mul {m : Matrix Lab (Lab × Lab) ℂ}
    (hB : B * m = flatMul (M.cellFineMul O hV hp pDL pDR) * (B ⊗ₖ B)) (a b : Matrix Lab Unit ℂ) :
    vecOp (M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B * (frobeniusLeftAction m a * b)) =
      (cellPairScale (q := q) (pair := pair))⁻¹ •
        (vecOp (M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B * a) *
          vecOp (M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B * b)) :=
  pairChartOfHost_mul _ (cellPairScale_ne M) (M.cellFineMul O hV hp pDL pDR) _
    (M.cellPadChart_mul O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv) B hB a b

/-- **The pair chart of the fine host carries the unit of the labels** to `t` times the identity of the pad, for a
label map carrying the label unit to the opened unit of the fine host. -/
theorem cellPairChartL_unit {η : Matrix Lab Unit ℂ}
    (hB : B * η = Chains.BimCat.mat (M.cellFineUnit O hV hp pDL pDR) * refCol (cornerRefFrobenius hV)) :
    vecOp (M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B * η) = cellPairScale (q := q) (pair := pair) • 1 :=
  pairChartOfHost_unit _ (cellPairScale_ne M) (M.cellFineUnit O hV hp pDL pDR) _
    (M.cellPadChart_unit O hV hp pDL pDR pAL pR1 pRv pAR pL1 c) B hB

include pLv in
/-- **The pair chart of the fine host is isometric up to the scalar of the cut of `B`** by the position of the
cell. -/
theorem cellPairChartL_iso {c' : ℂ}
    (hB : Bᴴ * Chains.BimCat.mat (unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
      (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL)) * B = c' • 1) :
    (M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B)ᴴ *
        M.cellPairChartL O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B = c' • 1 := by
  refine pairChartOfHost_iso _ _ B ?_
  have h := congrArg Chains.BimCat.mat (M.cellPadChart_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv)
  rw [Chains.BimCat.mat_comp, Chains.BimCat.mat_adj] at h
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Chains.BimCat.mat _)ᴴ, h, ← Matrix.mul_assoc, hB]

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
