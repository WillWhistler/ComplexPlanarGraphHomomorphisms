module

public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord
public import SymPlGH.Paper.Section13CompletionActions

/-!
# Reading the turned passage on the unit

Contracting the numbering input of the intertwining equation with the unit
recovers the coefficients of the left multiplication blocks. The inverse
passage takes the unit on the right back to the unit on the left.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record
open scoped Matrix Kronecker

variable {k : ℕ} {Y W : Type}

private theorem turn_contract {U V : Type} [Fintype V] (M : Matrix U V ℂ)
    (N : Matrix V ((W × Y) × Fin k) ℂ) (u : U) (w : W) (v : Y) (η : Fin k → ℂ) :
    ∑ n, (M * N) u ((w,v),n) * η n = ∑ r, M u r * ∑ n, N r ((w,v),n) * η n := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem turn_sum_reverse {U V J : Type} [Fintype U] [Fintype V] [Fintype J]
    (f : U → V → J → ℂ) :
    ∑ u, ∑ v, ∑ j, f u v j = ∑ j, ∑ v, ∑ u, f u v j := by
  rw [Finset.sum_comm]
  conv_lhs => enter [2, v]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem turn_coeff_unit (A : RegAlgebra (Fin k) ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (D : Fin k → Matrix Y Y ℂ) (G : Matrix (Y × Fin k) (Y × Fin k) ℂ)
    (hG : G = ∑ i, D i ⊗ₖ leftMulR A (Pi.single i 1)) (y : Y) (i : Fin k) (v : Y) :
    ∑ n, G (y,i) (v,n) * A.unit n = D i y v := by
  have hsing (a : Fin k) : ∑ n, leftMulR A (Pi.single a 1) i n * A.unit n = if i = a then 1 else 0 := by
    rw [← hmu]
    exact Finset.sum_congr rfl fun n _ => by rw [mul_comm]; simp [leftMulR, Pi.single_apply]
  simp only [hG, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hsing, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

private theorem turn_inv_unit (A : RegAlgebra (Fin k) ℂ)
    (q : RefPassage (Fin k) W ℂ) (hu : q.PassUnit A) (i : Fin k) (j a : W) :
    ∑ n, q.cinv (i,j) (a,n) * A.unit n = if j = a then A.unit i else 0 := by
  have h := congrFun (congrFun (cinv_mul_unitColsRight A q hu) (i,j)) a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, unitColsRight, unitCols, Matrix.of_apply,
    mul_ite, mul_zero] at h
  rw [← h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Extract the block identity for the coefficients of an operator commuting
with the turned passage. -/
theorem chart_turn_entry (A : RegAlgebra (Fin k) ℂ)
    (hmu : ∀ i a, ∑ b, A.unit b * A.mul i (a,b) = if i = a then 1 else 0)
    (q : RefPassage (Fin k) W ℂ) (hu : q.PassUnit A) (hq : q.cinv = q.cᴴ)
    (P : Matrix (Y × W) (W × Y) ℂ) (D : Fin k → Matrix Y Y ℂ)
    (G : Matrix (Y × Fin k) (Y × Fin k) ℂ)
    (hG : G = ∑ i, D i ⊗ₖ leftMulR A (Pi.single i 1))
    (hz : let Z : Matrix ((Y × Fin k) × W) ((W × Y) × Fin k) ℂ :=
        ((1 : Matrix Y Y ℂ) ⊗ₖ q.cᴴ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
          (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
      (G ⊗ₖ (1 : Matrix W W ℂ)) * Z =
        Z * ((1 : Matrix W W ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _))
    (i : Fin k) (j w : W) :
    D i * passageBlock P j w =
      ∑ a, ∑ t, q.cinv (i,j) (a,t) • (passageBlock P a w * D t) := by
  let Z : Matrix ((Y × Fin k) × W) ((W × Y) × Fin k) ℂ :=
    ((1 : Matrix Y Y ℂ) ⊗ₖ q.cᴴ).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) *
      (P ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))
  let K : Matrix ((W × Y) × Fin k) ((W × Y) × Fin k) ℂ :=
    ((1 : Matrix W W ℂ) ⊗ₖ G).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)
  change (G ⊗ₖ (1 : Matrix W W ℂ)) * Z = Z * K at hz
  have hZ (y : Y) (r : Fin k) (b u : W) (v : Y) (n : Fin k) :
      Z ((y,r),b) ((u,v),n) = ∑ a, q.cinv (r,b) (a,n) * P (y,a) (u,v) := by
    simp only [Z, hq, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.one_apply, ite_mul, mul_ite, one_mul,
      mul_one, zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext y v
  have hZu (z : Y) (r : Fin k) (b : W) :
      ∑ n, Z ((z,r),b) ((w,v),n) * A.unit n = A.unit r * P (z,b) (w,v) := by
    simp only [hZ, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ a, (∑ n, q.cinv (r,b) (a,n) * A.unit n) * P (z,a) (w,v) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
      _ = _ := by simp [turn_inv_unit A q hu]
  have hKu (u : W) (z : Y) (t : Fin k) :
      ∑ n, K ((u,z),t) ((w,v),n) * A.unit n = if u = w then D t z v else 0 := by
    by_cases h : u = w <;> simp [K, h, turn_coeff_unit A hmu D G hG]
  have h := congrArg (fun C => ∑ n, C ((y,i),j) ((w,v),n) * A.unit n) hz
  rw [turn_contract, turn_contract] at h
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, hZu, mul_ite,
      mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Matrix.mul_apply, passageBlock]
    simp only [← mul_assoc, ← Finset.sum_mul, turn_coeff_unit A hmu D G hG]
  · simp only [Fintype.sum_prod_type, hKu, mul_ite, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [hZ, Finset.sum_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Finset.mul_sum, passageBlock, mul_assoc]
    exact turn_sum_reverse _

end SymPlGH.Paper.Section15Steps
