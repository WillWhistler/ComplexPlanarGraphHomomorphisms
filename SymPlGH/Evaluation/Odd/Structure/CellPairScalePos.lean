module

public import SymPlGH.Evaluation.Odd.Structure.CellPairChartR1
public import SymPlGH.Evaluation.Odd.Structure.ShorePairAt
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares

/-!
# The scale of the pair chart of a cell is positive (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17.

* `pairChart_scale_pos`: a pair chart `L` with `Lᴴ L = c` for a real `c ≥ 0` that carries a vector to a nonzero multiple
  of the identity of a nonempty wire has `c > 0`;
* `cellPad_nonempty`: the pad `S = z_c W` of a cell has a coordinate: its dimension is `Tr_W(l(z_c)) = (|S||T|/q) k`;
* `cellPairChartL_scale_pos`: **the scale of the pair chart of the fine host at a cell is positive**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker ComplexOrder

/-- **A pair chart carrying a vector to a nonzero multiple of the identity of a nonempty wire has positive scale.** -/
theorem pairChart_scale_pos {Y Lab : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Lab] [DecidableEq Lab]
    (L : Matrix (Y × Y) Lab ℂ) (η : Matrix Lab Unit ℂ) {t : ℂ} (ht : t ≠ 0) (hunit : vecOp (L * η) = t • 1)
    {c : ℝ} (hc : 0 ≤ c) (hiso : Lᴴ * L = (c : ℂ) • 1) : 0 < c := by
  rcases hc.lt_or_eq with h | h
  · exact h
  · exfalso
    have hL : L = 0 := by
      rw [← conjTranspose_mul_self_eq_zero, hiso, ← h, Complex.ofReal_zero, zero_smul]
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    have h1 := congrFun (congrFun hunit y) y
    rw [hL, Matrix.zero_mul, vecOp_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h1
    exact ht h1.symm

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

/-- **The pad of a cell has a coordinate**: its dimension is `Tr_W(l(z_c)) = (|S||T|/q) k ≠ 0`. -/
theorem cellPad_nonempty (hk : 0 < (cornerRefFrobenius hV).k) :
    Nonempty (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have htr := Chains.BimCat.trace_cutObj_right (M.cellPos O hV c) (M.cellPos_central O hV c)
    (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c) 1
  have hw : ((carrierData O.res M.L1 hV hp pL1).letter.bim.left (M.cellPos O hV c) *
      (carrierData O.res M.L1 hV hp pL1).letter.bim.right (op 1)).trace =
      ((pair.rightSupport.card : ℂ) * pair.leftSupport.card * (q : ℂ)⁻¹) * (cornerRefFrobenius hV).τ 1 :=
    M.toPair.trace_wire_cell O hV hp (by exact pL1) c 1
  have h0 : ((Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.right
        (op 1)).trace = 0 := by
    haveI := hne
    simp only [Matrix.trace]
    exact Fintype.sum_empty _
  rw [h0] at htr
  rw [← htr, refTau_one] at hw
  have hs := M.cellScale_ne
  have hk' : ((cornerRefFrobenius hV).k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact mul_ne_zero hs hk' hw.symm

include pAL pR1 pRv pAR pL1 pLv in
/-- **The scale of the pair chart of the fine host at a cell is positive**: for a label map with the laws of the label
opening, `Lᴴ L = c` with `c > 0`. -/
theorem cellPairChartL_scale_pos (hk : 0 < (cornerRefFrobenius hV).k) {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    (B : Matrix (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL).bim.ι Lab ℂ) {η : Matrix Lab Unit ℂ}
    (hBη : B * η = Chains.BimCat.mat (M.cellFineUnit O hV hp pDL pDR) * refCol (cornerRefFrobenius hV)) {c' : ℝ}
    (hc' : 0 ≤ c')
    (hB : Bᴴ * Chains.BimCat.mat (unitLeft (Chains.BimCat.centralUnit (M.cellPos O hV c) (M.cellPos_central O hV c))
      (FO O.res hV hp M.DR pDR ⊗ FO O.res hV hp M.DL pDL)) * B = (c' : ℂ) • 1) : 0 < c' := by
  have := M.cellPad_nonempty O hV hp pL1 c hk
  exact pairChart_scale_pos _ η (cellPairScale_ne M)
    (M.cellPairChartL_unit O hV hp pDL pDR pAL pR1 pRv pAR pL1 c B hBη) hc'
    (M.cellPairChartL_iso O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv B hB)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
