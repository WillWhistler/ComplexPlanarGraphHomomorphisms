module

public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
/-!
# The passed partition at the relative units is the head (Lemma 15.17)

Lemma 15.17 (the action of the opened `J` on the physical pair, brought past the first
letter), Lemma 15.17 (the relative units are natural for the half-passages).

Let `a_(x t)` be the relative unit columns of a code (`e_t = a|t⟩`), natural for the passage `S` of the code through
the first letter with the old blocks `B_(u t)`: `Σ_x a_(x t) S_(k x) = Σ_u a_(k u) B_(u t)`. If the reference action
`Q` reads the relative units as `Q(e_u) = [u = o] 1` (`refAction_relUnit` from `Q(e_u) = 0` off `o` and `Q(η) = 1`),
then the passed partition `ρ_x = Σ_l Q_l (S_(ι l, x) ⊗ 1)` reads them as the heads,
`ρ(e_t) = B_(o t) ⊗ 1` (`refPassedPartition_relUnit`). For a faithful passed partition with the trace law of a code
and a self-adjoint idempotent head, the left head column `conj tr((B_(o t) ⊗ 1) ρ_x) / d` is then the relative unit
column `e_t`, idempotent in the product of the code (`passedHeadColumn_eq`, `passedHeadColumn_idem`): the passed
weights need no transport of the middle weights.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y₁ Y₂ H Λ T : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype H]
  [DecidableEq H] [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]

private theorem sum_kron_one {ι m n p : Type} [Fintype ι] [DecidableEq p] (A : ι → Matrix m n ℂ) :
    (∑ i, A i) ⊗ₖ (1 : Matrix p p ℂ) = ∑ i, A i ⊗ₖ (1 : Matrix p p ℂ) := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- **The reference action at the relative units**: `Q(e_u) = 0` off the copied pin `o` and `Σ_u Q(e_u) = 1` give
`Q(e_u) = [u = o] 1`. -/
theorem refAction_relUnit (ι : Λ → H) (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (a : H → T → ℂ) (o : T)
    (hoff : ∀ u, u ≠ o → ∑ l, a (ι l) u • Q l = 0) (hsum : ∑ u, ∑ l, a (ι l) u • Q l = 1) (u : T) :
    ∑ l, a (ι l) u • Q l = if u = o then 1 else 0 := by
  by_cases hu : u = o
  · subst hu
    rw [ite_eq_left rfl, ← hsum, Finset.sum_eq_single u (fun v _ hv => hoff v hv) (by simp)]
  · rw [ite_eq_right hu, hoff u hu]

/-- **The passed partition at the relative units is the head** (Lemma 15.17): `ρ(e_t) = B_(o t) ⊗ 1`. -/
theorem refPassedPartition_relUnit (S : Matrix (Y₁ × H) (H × Y₁) ℂ) (ι : Λ → H)
    (Q : Λ → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (a : H → T → ℂ) (B : T → T → Matrix Y₁ Y₁ ℂ) (o : T)
    (hnat : ∀ l t, ∑ x, a x t • passageBlock S (ι l) x = ∑ u, a (ι l) u • B u t)
    (hQ : ∀ u, ∑ l, a (ι l) u • Q l = if u = o then 1 else 0) (t : T) :
    ∑ x, a x t • refPassedPartition S ι Q x = B o t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  have e1 : ∑ x, a x t • refPassedPartition S ι Q x =
      ∑ l, Q l * ((∑ x, a x t • passageBlock S (ι l) x) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    unfold refPassedPartition
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sum_kron_one, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Matrix.smul_kronecker, Matrix.mul_smul]
  have e2 : ∑ l, Q l * ((∑ x, a x t • passageBlock S (ι l) x) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) =
      ∑ u, (∑ l, a (ι l) u • Q l) * (B u t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    simp only [hnat, sum_kron_one, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_kronecker, Matrix.mul_smul,
      Matrix.smul_mul]
    exact Finset.sum_comm
  rw [e1, e2, Finset.sum_eq_single o (fun u _ hu => by rw [hQ u, ite_eq_right hu, Matrix.zero_mul]) (by simp),
    hQ o, ite_eq_left rfl, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Codes
