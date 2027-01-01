module

public import SymPlGH.Paper.Section15PiecesChartStepDefs
public import SymPlGH.Paper.Section15PiecesChartGramNaturality

/-!
# Lemma 15.75 · Passing a tail operator through the first chart action
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker
open SymPlGH.Even.Record (PassReaderNatural)

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option autoImplicit false

variable {U H Y W : Type} [Fintype U] [DecidableEq U] [Fintype H]
  [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

set_option maxHeartbeats 800000 in
/-- The reader naturality identity with the numbering wire and the last wire in place. -/
theorem chart_step_act_pass (U : Type) [Fintype U] [DecidableEq U]
    (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ) (C : Matrix (H × W) (W × H) ℂ)
    (hn : PassReaderNatural P C B) :
    chartStepAct U B P * (chartStepPass U C ⊗ₖ (1 : Matrix Y Y ℂ)) =
      chartStepPass U P * chartActBeside (U × W) (chartSliceArray B) := by
  ext ⟨⟨i,y⟩,a⟩ ⟨⟨⟨j,c⟩,x⟩,z⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, chartStepAct, Matrix.of_apply, chartStepPass,
    Matrix.submatrix_apply, Equiv.prodAssoc_apply, chartActBeside_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, ite_and]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul, mul_one, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  by_cases e : i = j
  · subst j
    have h := congrFun (congrFun (hn a c x) y) z
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [Finset.sum_comm]
    simpa only [chartSliceArray, Matrix.of_apply, ite_true, passageBlock, Matrix.mul_apply, mul_comm] using h.symm
  · simp [e]

variable [DecidableEq H]

/-- An operator passed through the chart bundle also intertwines the first chart action. -/
theorem chart_step_intertwine
    (B : H → Matrix Y Y ℂ) (P : Matrix (Y × W) (W × Y) ℂ) (C : Matrix (H × W) (W × H) ℂ)
    (hn : PassReaderNatural P C B) (hP : Pᴴ * P = 1) (hC : C * Cᴴ = 1)
    (A : Matrix (U × W) (U × W) ℂ) (J : Matrix ((U × H) × W) ((U × H) × W) ℂ)
    (hJ : J * chartStepPass U C = chartStepPass U C * (A ⊗ₖ (1 : Matrix H H ℂ))) :
    chartStepPass U P * (A ⊗ₖ (1 : Matrix Y Y ℂ)) * (chartStepPass U P)ᴴ * chartStepAct U B P =
      chartStepAct U B P * (J ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hp : (chartStepPass U P)ᴴ * chartStepPass U P = 1 := by
    rw [chartStepPass, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hP, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hc : chartStepPass U C * (chartStepPass U C)ᴴ = 1 := by
    rw [chartStepPass, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hC, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  let K := chartStepPass U C ⊗ₖ (1 : Matrix Y Y ℂ)
  have hk : K * Kᴴ = 1 := by
    unfold K
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hc, Matrix.one_mul, Matrix.one_kronecker_one]
  have hj : (J ⊗ₖ (1 : Matrix Y Y ℂ)) * K =
      K * ((A ⊗ₖ (1 : Matrix H H ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    unfold K
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hJ]
  have cancel {T : Type} (F G : Matrix T (((U × H) × W) × Y) ℂ) (h : F * K = G * K) : F = G := by
    have h' := congrArg (fun M => M * Kᴴ) h
    simpa only [Matrix.mul_assoc, hk, Matrix.mul_one] using h'
  apply cancel
  have hn' := chart_step_act_pass U B P C hn
  rw [Matrix.mul_assoc _ _ K, Matrix.mul_assoc (chartStepAct U B P), hj, ← Matrix.mul_assoc (chartStepAct U B P)]
  unfold K
  rw [hn', Matrix.mul_assoc _ (chartStepPass U P)ᴴ, ← Matrix.mul_assoc (chartStepPass U P)ᴴ, hp,
    Matrix.one_mul, Matrix.mul_assoc, chartActBeside_intertwine, Matrix.mul_assoc]

end SymPlGH.Paper.Section15Steps
