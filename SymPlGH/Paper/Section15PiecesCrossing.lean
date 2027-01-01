module

public import SymPlGH.Paper.Section15PiecesBalancedChart
public import SymPlGH.Even.Record.ActionReaderCoaction

/-!
# Moving a slice of a natural reader through the passage

For Lemma 15.72, the inverse passage through the line of a reader gives the coefficients
of a slice conjugated by the passage through the numbered wire.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (PassReaderNatural passReaderNatural_iff lineSlice)
open scoped Kronecker

variable {Λ Y H : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H]

/-- Pass a slice back through the wire using naturality and the inverse passage through
the reader line. The two passages need only be invertible. -/
theorem passedSlice_entry (P : RefPassage Λ Y ℂ) (Q : RefPassage Λ H ℂ)
    (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B) (h : H) (i n : Λ) (y' y : Y) :
    (P.cinv * (B h ⊗ₖ (1 : Matrix Λ Λ ℂ)) * P.c) (i,y') (n,y) =
      ∑ j, Q.cinv (i,j) (h,n) * B j y' y := by
  let D := fun j => P.cinv * (B j ⊗ₖ (1 : Matrix Λ Λ ℂ)) * P.c
  have he (j : H) : (1 : Matrix Λ Λ ℂ) ⊗ₖ B j =
      ∑ l, D l * (lineSlice Q.c l j ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    have e := congrArg (fun X => P.cinv * X) ((passReaderNatural_iff P.c Q.c B).mp hnat j)
    rw [← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul, Matrix.mul_sum] at e
    simp only [← Matrix.mul_assoc] at e
    exact e
  let f := fun p : H × Λ => D p.1 (i,y') (p.2,y)
  let g := fun p : Λ × H => (1 : Matrix Λ Λ ℂ) i p.1 * B p.2 y' y
  have hfg : f ᵥ* Q.c = g := by
    funext ⟨k,j⟩
    have e := congrFun (congrFun (he j).symm (i,y')) (k,y)
    simpa only [f, g, Matrix.vecMul, dotProduct, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, lineSlice,
      Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using e
  have hf : f = g ᵥ* Q.cinv := by
    rw [← hfg, Matrix.vecMul_vecMul, Q.c_cinv, Matrix.vecMul_one]
  change f (h,n) = _
  rw [hf]
  simp only [g, Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.one_apply_eq, one_mul, mul_comm]

end SymPlGH.Paper.Section15Steps
