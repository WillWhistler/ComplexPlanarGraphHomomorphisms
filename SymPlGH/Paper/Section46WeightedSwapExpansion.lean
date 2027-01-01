module

public import SymPlGH.Paper.Section46WeightedSwapWord

/-!
# The exchange matrix in the Clifford trace-dual basis

Flatten each basis matrix to a column and each trace-dual matrix to a row.
Their product in one order is the identity by orthogonality. In the other
order its entries give the required Kronecker expansion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.MatchgateCycles.Weighted.Swap

open Matrix Finset Clifford
open scoped Kronecker

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem flipMatrix_of_trace_dual (A B : K → Matrix I I ℂ)
    (hdim : Fintype.card K = Fintype.card (I × I))
    (hdual : ∀ s t, trace (A s * B t) = if s = t then 1 else 0) :
    flipMatrix I = ∑ s, A s ⊗ₖ B s := by
  let X : Matrix K (I × I) ℂ := Matrix.of fun s p => A s p.1 p.2
  let Y : Matrix (I × I) K ℂ := Matrix.of fun p t => B t p.2 p.1
  have hXY : X * Y = 1 := by
    ext s t
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simpa only [X, Y, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      using hdual s t
  have hYX : Y * X = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ ℂ hdim).mp hXY
  ext ⟨i, j⟩ ⟨k, m⟩
  have h := congrArg (fun M : Matrix (I × I) (I × I) ℂ => M (m, j) (i, k)) hYX
  simpa only [X, Y, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply, Prod.mk.injEq,
    flipMatrix, Matrix.sum_apply, Matrix.kroneckerMap_apply, mul_comm, eq_comm] using h.symm

/-- The sign of the reversal of a length-`n` monomial, divided by the dimension. -/
def weight (I : Type) [Fintype I] (n : ℕ) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * (-1 : ℂ) ^ n.choose 2

variable {γ : K → Matrix I I ℂ}

theorem word_trace_dual [Nonempty I] (h : IsClifford γ) (hK : Even (Fintype.card K))
    (s t : Finset K) :
    trace ((weight I s.card • word γ s) * word γ t) = if s = t then 1 else 0 := by
  rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  by_cases hst : s = t
  · subst t
    have hn : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [ite_eq_left rfl, word_sq h, trace_smul, smul_eq_mul, trace_one, weight]
    calc
      _ = (Fintype.card I : ℂ)⁻¹ * Fintype.card I *
          ((-1 : ℂ) ^ s.card.choose 2 * (-1) ^ s.card.choose 2) := by ring
      _ = 1 := by
        rw [inv_mul_cancel₀ hn, ← pow_add, ← two_mul, pow_mul]
        norm_num
  · rw [ite_eq_right hst, trace_word_mul_of_ne h hK hst, mul_zero]

theorem flipMatrix_eq_sum_word [Nonempty I] (h : IsClifford γ) (hK : Even (Fintype.card K))
    (hdim : Fintype.card (Finset K) = Fintype.card (I × I)) :
    flipMatrix I = ∑ s : Finset K, weight I s.card • (word γ s ⊗ₖ word γ s) := by
  rw [flipMatrix_of_trace_dual (fun s => weight I s.card • word γ s) (word γ)
    hdim (word_trace_dual h hK)]
  refine Finset.sum_congr rfl fun s _ => ?_
  ext i j
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

end SymPlGH.Paper.MatchgateCycles.Weighted.Swap
