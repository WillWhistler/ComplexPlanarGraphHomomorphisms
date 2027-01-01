module

public import SymPlGH.Paper.Section15PiecesChartProduct

/-!
# The right numbering action on the balanced chart

Decompose each column of the right action into pure tensors. The exchange
law identifies their chart values with composition on the right by the
left multiplication of the numbering.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype H] [DecidableEq H]

private theorem numberedRightAct_col_pure (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ)
    (z : Λ → ℂ) (i : Λ) (h : H) :
    (numberedRightAct A Q z).col (i,h) =
      ∑ n, z n • (∑ r, ∑ t, Q.cinv (r,t) (h,n) •
        chartPure (fun a => A.mul a (i,r)) (Pi.single t 1)) := by
  funext ⟨k,j⟩
  simp only [Matrix.col_apply, numberedRightAct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, chartPure, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun r _ => by ring

/-- A numbering acting on the right of the lifted input acts by composition
on the right of its chart value. -/
theorem liftChart_right (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A)
    (Q : RefPassage Λ H ℂ) (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)
    (z : Λ → ℂ) (a : Λ × H → ℂ) :
    liftChart A P B (numberedRightAct A Q z *ᵥ a) =
      liftChart A P B a * (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have ha : numberedRightAct A Q z *ᵥ a =
      ∑ i, ∑ h, a (i,h) • (numberedRightAct A Q z).col (i,h) := by
    funext p
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_comm]
  have hexpand : liftChart A P B a =
      ∑ i, ∑ h, a (i,h) • ((leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        passedSlice P (B h)) := balancedCore_chartSliceSum A hA hmu P hL hU B a
  have hz : (leftMulR A z ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ n, z n • (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    ext ⟨u,y⟩ ⟨v,w⟩
    simp [Matrix.kroneckerMap_apply, leftMulR, Pi.single_apply, Matrix.sum_apply,
      Finset.sum_mul, mul_assoc, mul_left_comm]
  rw [ha, hexpand]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  have hprod (r : Λ) (t : H) :
      (leftMulR A (Pi.single i 1) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((leftMulR A (Pi.single r 1) ⊗ₖ (1 : Matrix Y Y ℂ)) * passedSlice P (B t)) =
      liftChart A P B (chartPure (fun k => A.mul k (i,r)) (Pi.single t 1)) := by
    have hm : regAlgProd A (Pi.single i 1) (Pi.single r 1) = fun k => A.mul k (i,r) := by
      funext k
      simp [regAlgProd, Pi.single_apply]
    rw [liftChart_pure A hA hmu P hL hU, ← Matrix.mul_assoc,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← leftMulR_regAlgProd _ hA, hm]
    simp [Pi.single_apply, ite_smul]
  rw [numberedRightAct_col_pure, hz, Matrix.mul_assoc]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul,
    passedSlice_exchange A hA hmu P hL hU Q B hnat, hprod]

end SymPlGH.Paper.Section15Steps

