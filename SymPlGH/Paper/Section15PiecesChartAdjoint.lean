module

public import SymPlGH.Paper.Section15PiecesChartExchange
public import SymPlGH.Paper.Section15PiecesChartLinearity

/-!
# Adjoint of the balanced action on a numbered lift

Taking adjoints reverses the left multiplication and the passed slice. The
inverse passage through the slice indices restores their original order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Matrix Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

/-- Conjugate the coefficients, take the adjoints of both factors and
exchange the two factors by the inverse passage. -/
def liftChartStar (A : RegAlgebra Λ ℂ) (Q : RefPassage Λ H ℂ)
    (S : Matrix H H ℂ) (a : Λ × H → ℂ) : Λ × H → ℂ :=
  ∑ i, ∑ h, star (a (i,h)) •
    (∑ j, S j h •
      (∑ n, regAlgStar A (Pi.single i 1) n • (fun p => Q.cinv p (j,n))))

/-- The balanced action carries the adjoint of a numbered lift to the
conjugate transpose on the numbered wire. -/
theorem liftChart_star (A : RegAlgebra Λ ℂ) (hA : A.Assoc)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a, b) = if i = a then 1 else 0)
    (P : RefPassage Λ Y ℂ) (hL : P.PassLeft A) (hU : P.PassUnit A) (hPu : P.cinv = P.cᴴ)
    (Q : RefPassage Λ H ℂ) (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)
    (S : Matrix H H ℂ) (hs : ∀ h, (B h)ᴴ = ∑ j, S j h • B j)
    (hAdj : ∀ i, (leftMulR A (Pi.single i 1))ᴴ =
      leftMulR A (regAlgStar A (Pi.single i 1))) (a : Λ × H → ℂ) :
    (liftChart A P B a)ᴴ = liftChart A P B (liftChartStar A Q S a) := by
  have hleft (x : Λ → ℂ) : (leftMulR A x ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ∑ n, x n • (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
      leftMulR_single, smul_eq_mul]
    rw [leftMulR, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hex (j : H) (n : Λ) :
      passedSlice P (B j) * (leftMulR A (Pi.single n 1) ⊗ₖ (1 : Matrix Y Y ℂ)) =
        liftChart A P B (fun p => Q.cinv p (j,n)) := by
    rw [passedSlice_exchange A hA hmu P hL hU Q B hnat, liftChart, LinearMap.comp_apply,
      balancedCore_chartSliceSum A hA hmu P hL hU]
  change (balancedCore A P (chartSliceSum A B a))ᴴ = _
  rw [balancedCore_chartSliceSum A hA hmu P hL hU]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, liftChartStar,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    hAdj, ← passedSlice_adj P hPu, hs, hleft]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, hex]

end SymPlGH.Paper.Section15Steps

