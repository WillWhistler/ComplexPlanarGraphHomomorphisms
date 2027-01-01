module

public import SymPlGH.Paper.Section15PiecesChartExchangeFour
public import SymPlGH.Paper.Section15PiecesChartLoopSwap
public import SymPlGH.Paper.Section15PairsOfLoopsProductRange

/-!
# Exchange of a pair of loops and a pair of grade-zero factors

The product of a pair in `J` with a pair in the chart algebra agrees with multiplication
after passage. In fact this holds on the larger range of two individual loops in the
first pair, before imposing their total grade.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine ChartExchangeFour
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

private theorem trail_lead_apply {W : Type} [Fintype W] [DecidableEq W]
    (C : Matrix (W × W) (W × W) ℂ) (o p : Quad W) :
    (trail C * lead C) o p =
      ∑ r : W × W, (∑ t, C (o.1.1, r.1) (p.1.1, t) * C (t, r.2) (p.1.2, p.2.1)) *
        ∑ t, C (o.1.2, o.2.1) (r.1, t) * C (t, o.2.2) (r.2, p.2.2) := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩⟩ := o
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := p
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, lead_apply, trail_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {q : ℕ} {Hc : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette Hc S T} {CR : MaskedHadamardClassNumbering Hc S}
  {CL : MaskedHadamardClassNumbering Hcᵀ T} (d : FineCodeData X CR CL)

private theorem chart_pairsMul_lead :
    pairsMul d true =
      ((loopMul d true ⊗ₖ loopMul d true) * lead (loopCross d true)).submatrix (pairSplit d true)
        (Equiv.prodCongr (pairSplit d true) (pairSplit d true)) := by
  have h : (pairCrossSplit d true ⊗ₖ (1 : Matrix (stringWire d (loopWord true)) (stringWire d (loopWord true)) ℂ)).submatrix
      (pairRegroupOut _) (pairRegroupIn _) = lead (loopCross d true) := by
    ext ⟨⟨i,j⟩,⟨k,l⟩⟩ ⟨⟨a,b⟩,⟨c,e⟩⟩
    simp only [lead_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, pairRegroupOut,
      pairRegroupIn, Equiv.coe_fn_mk, pairCrossSplit, Equiv.prodCongr_apply, Prod.map, Equiv.coe_refl,
      id, stringCross_pairWord_apply, Equiv.apply_symm_apply, Matrix.one_apply]
  rw [pairsMul_eq_compose, loopPairCompose_eq, h]

private theorem chart_pairCross_trail_lead :
    stringCross d (pairWord true) (pairWord true) =
      (trail (loopCross d true) * lead (loopCross d true)).submatrix
        (Equiv.prodCongr (pairSplit d true) (pairSplit d true))
        (Equiv.prodCongr (pairSplit d true) (pairSplit d true)) := by
  ext ⟨y',y⟩ ⟨x,x'⟩
  rw [stringCross_append_right, Matrix.submatrix_apply, trail_lead_apply]
  refine Fintype.sum_equiv (pairSplit d true) _ _ fun r => ?_
  rw [stringCross_pairWord_apply, stringCross_pairWord_apply]
  rfl

/-- Exchange on two loops and two grade-zero elements before the total grade cut. -/
theorem chart_pairs_exchange_range :
    let P := gradeZeroProj d (loopWord true)
    let D := (P ⊗ₖ P).submatrix (pairSplit d true) (pairSplit d true)
    pairsMul d true * (loopPairProj d true ⊗ₖ D) =
      pairsMul d true * stringCross d (pairWord true) (pairWord true) * (loopPairProj d true ⊗ₖ D) := by
  let P := gradeZeroProj d (loopWord true)
  let D := (P ⊗ₖ P).submatrix (pairSplit d true) (pairSplit d true)
  let A := loopProj d true
  let e := Equiv.prodCongr (pairSplit d true) (pairSplit d true)
  have h : loopPairProj d true ⊗ₖ D = ((A ⊗ₖ A) ⊗ₖ (P ⊗ₖ P)).submatrix e e := rfl
  have he := ChartExchangeFour.exchange (loopCross d true) (loopMul d true) A P
    (chart_loop_mixed_cross d) (chart_loop_mixed_twice d) (chart_loop_exchange d) (chart_loop_exchange_rev d)
  dsimp only at he ⊢
  rw [h, chart_pairsMul_lead, chart_pairCross_trail_lead, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, he]

/-- Exchange through the inclusions of the pairs of loops and the chart algebra. -/
theorem chart_pairs_exchange {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']
    {ι : Matrix (stringWire d (pairWord true)) K ℂ} {ι' : Matrix (stringWire d (pairWord true)) K' ℂ}
    (hι : ιᴴ * ι = 1) (hp : ι * ιᴴ = pairLoopsProj d true) (hι' : ι'ᴴ * ι' = 1)
    (hp' : ι' * ι'ᴴ = (gradeZeroProj d (loopWord true) ⊗ₖ gradeZeroProj d (loopWord true)).submatrix
      (pairSplit d true) (pairSplit d true)) :
    pairsMul d true * (ι ⊗ₖ ι') =
      pairsMul d true * stringCross d (pairWord true) (pairWord true) * (ι ⊗ₖ ι') := by
  have hloop : loopPairProj d true * pairLoopsProj d true = pairLoopsProj d true := by
    rw [pairLoopsProj, ← Matrix.mul_assoc, loopPairProj_comm, Matrix.mul_assoc,
      (loopPairProj_isOrth d true).idempotent]
  have hi : pairLoopsProj d true * ι = ι := by rw [← hp, Matrix.mul_assoc, hι, Matrix.mul_one]
  have hfix : loopPairProj d true * ι = ι := by
    calc loopPairProj d true * ι = loopPairProj d true * (pairLoopsProj d true * ι) := by rw [hi]
      _ = ι := by rw [← Matrix.mul_assoc, hloop, hi]
  have hx := chart_pairs_exchange_range d
  dsimp only at hx
  rw [← hp'] at hx
  have h := congrArg (· * (ι ⊗ₖ ι')) hx
  simpa only [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hfix, hι', Matrix.mul_one] using h

end SymPlGH.Paper.Section15Steps
