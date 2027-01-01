module

public import SymPlGH.Evaluation.Odd.Structure.CellLabelChart
public import SymPlGH.Evaluation.Odd.Fine.LabelHost
public import SymPlGH.Evaluation.Odd.Fine.CutRhoPair

/-!
# The cut-wire representation of the fine host at a cell (Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

At a cell `c` of a support pair with fine code data `d` (the fine family of the shores, `d.twist`), the label algebra of
the fine host (`FineCodeData.labelUngraded`, the product `(μ_R ⊗ μ_L)(1 ⊗ τ ⊗ 1)` with the passage `τ` of `d`, the unit
`η ⊗ η`) acts on the pad `S = z_c W` of the cell through the pair chart of its labels (`cellLabelChart`): `τ` is the
mixed exchange of the fine family of the shores (`cellExch_eq`, both are the conjugate double fine four-cycle) and
`η ⊗ η` is the column of ones (`hostLabelUnit_eq_onesCol`). So the matching cut of the fine host has a cut-wire
representation on the pad (`cellCutRepresentation`, `pairCutRepresentation`), with `ρ(L_a) = t⁻¹ (L a)_(s t)`.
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
  (d : FineCodeData M.X charts.right charts.left)

/-- **The passage `τ` of the fine code data is the mixed exchange of the fine family of the shores**: both are the
conjugate double fine four-cycle (Lemma 15.16). -/
theorem cellExch_eq : d.exch false true = (M.family.exchange false true).exchange :=
  d.twist.trans M.family_twist.symm

/-- **The unit of the label algebra is the column of ones.** -/
theorem hostLabelUnit_eq_onesCol :
    (FineCodeData.hostLabelUnit (S := pair.rightSupport) (T := pair.leftSupport)) =
      onesCol (pair.leftSupport × pair.rightSupport) := by
  ext ⟨a, b⟩ u
  simp [FineCodeData.hostLabelUnit, columnTensor, onesCol]

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (pLv : CPass O.res V M.Lv) (hk : 0 < (cornerRefFrobenius hV).k)

/-- **The cut-wire representation of the matching cut of the fine host on the pad of a cell** (Lemma 15.17): the label
algebra acting on the pad through the pair chart of its labels, with the scales `t⁻¹`, `t`. -/
def cellCutRepresentation :
    Selection.CutRepresentation d.labelUngraded.toMatchingCutAlgebra
      (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
        (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.ι :=
  haveI := M.cellPad_nonempty O hV hp pL1 c hk
  pairCutRepresentation d.labelUngraded (M.cellLabelChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 c)
    (cellPairScale (q := q) (pair := pair))⁻¹ (cellPairScale (q := q) (pair := pair)) (M.cellLabelScale O hV c)
    (M.cellLabelChart_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv)
    (fun a b => by
      have h := M.cellLabelChart_mul O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv a b
      rw [← M.cellExch_eq d] at h
      exact h)
    (by
      have h := M.cellLabelChart_unit O hV hp pDL pDR pAL pR1 pRv pAR pL1 c
      rw [← hostLabelUnit_eq_onesCol (pair := pair)] at h
      exact h)
    (cellPairScale_inv_mul M)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
