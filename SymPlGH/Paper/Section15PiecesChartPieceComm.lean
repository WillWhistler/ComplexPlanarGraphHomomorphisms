module

public import SymPlGH.Paper.Section15PiecesChartExchange

/-!
# Commutation of a chart slice with an opened operator

For Lemma 15.72, an exchange identity for the host operators offsets the action of
the passage on the coefficients of the opened operator. Consequently a passed
slice of the chart commutes with that operator.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (PassReaderNatural)
open scoped Kronecker

variable {Λ Y H J : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
  [Fintype H] [DecidableEq H] [Fintype J]

/-- Commutation with the opened sum follows from the passage of its coefficients
through the reader line and the exchange of its host operators with the slices. -/
theorem passedSlice_comm_opened (P : RefPassage Λ Y ℂ) (Q : RefPassage Λ H ℂ)
    (B : H → Matrix Y Y ℂ) (hnat : PassReaderNatural P.c Q.c B)
    (Z : J → Matrix Λ Λ ℂ) (T : J → Matrix Y Y ℂ) (L : J → J → Matrix H H ℂ)
    (hz : ∀ t, Q.cinv * ((1 : Matrix H H ℂ) ⊗ₖ Z t) * Q.c = ∑ s, Z s ⊗ₖ L t s)
    (hb : ∀ s b, T s * B b = ∑ t, ∑ j, L t s j b • (B j * T t)) (h : H) :
    (∑ s, Z s ⊗ₖ T s) * passedSlice P (B h) = passedSlice P (B h) * (∑ s, Z s ⊗ₖ T s) := by
  let C := fun j => Matrix.of fun i n => Q.cinv (i,j) (h,n)
  have hslice : passedSlice P (B h) = ∑ j, C j ⊗ₖ B j := by
    ext ⟨i,y'⟩ ⟨n,y⟩
    rw [passedSlice_apply, passedSlice_entry P Q B hnat]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, C, Matrix.of_apply]
  have hQ (t : J) : Q.cinv * ((1 : Matrix H H ℂ) ⊗ₖ Z t) = (∑ s, Z s ⊗ₖ L t s) * Q.cinv := by
    rw [← hz t, Matrix.mul_assoc _ Q.c, Q.c_cinv, Matrix.mul_one]
  have hC (j : H) (t : J) : C j * Z t = ∑ s, ∑ b, L t s j b • (Z s * C b) := by
    ext i n
    have e := congrFun (congrFun (hQ t) (i,j)) (h,n)
    rw [mul_one_kron_apply, Matrix.sum_mul] at e
    rw [Matrix.mul_apply]
    simp only [C, Matrix.of_apply]
    rw [e]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum, Matrix.of_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hslice, Matrix.sum_mul, Matrix.sum_mul]
  simp only [Matrix.mul_sum, ← Matrix.mul_kronecker_mul, hb, hC, sum_kronecker',
    kronecker_sum', Matrix.smul_kronecker, Matrix.kronecker_smul]
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p => (p.2.2.2, p.2.2.1, p.1, p.2.1),
    fun q => (q.2.2.1, q.2.2.2, q.2.1, q.1), fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

end SymPlGH.Paper.Section15Steps
