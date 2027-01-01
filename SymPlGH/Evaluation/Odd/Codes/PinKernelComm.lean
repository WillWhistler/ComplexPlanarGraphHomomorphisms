module

public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorPins

/-!
# A matrix linear over the point projections and the right actions through a passage commutes with the pin kernels

Lemma 15.17 (the reading of an actual map is linear over the one-slot algebra: it commutes with
the left multiplications and with the right actions through the passage), Lemma 15.17.

The right action of `z` through a passage `c`, `cᴴ (1 ⊗ diag z) c`, has the entries `Σ_x z_x K_(p p' x)` in the pin
kernels of `c` (`rightPassMat`, `rightPass_apply`). If a pin-diagonal matrix `R` on `X × Z` commutes with these
right actions, its blocks satisfy `R_p K_(p p' x) = K_(p p' x) R_(p')` (`pinBlock_pinKernel_comm`), also in
reindexed carrier coordinates (`pinKernel_reindexCarrier`, `pinBlock_pinKernel_comm_reindex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Generic

variable {X Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- **The right action of `z` through a passage `c`**: `cᴴ (1 ⊗ diag z) c`. -/
def rightPassMat (c : Matrix (Z × X) (X × Z) ℂ) (z : X → ℂ) : Matrix (X × Z) (X × Z) ℂ :=
  c.conjTranspose * ((1 : Matrix Z Z ℂ) ⊗ₖ diagonal z) * c

/-- The entries of the right action of `z` through a passage `c`: `Σ_x z_x K_(p p' x)(a, s)`. -/
theorem rightPass_apply (c : Matrix (Z × X) (X × Z) ℂ) (z : X → ℂ) (p p' : X) (a s : Z) :
    rightPassMat c z (p, a) (p', s) = ∑ x, z x * pinKernel c p p' x a s := by
  unfold rightPassMat
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, diagonal_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, pinKernel, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  ring

/-- **The blocks of a pin-diagonal matrix commuting with the right actions through a passage commute with the pin
kernels**: `R_p K_(p p' x) = K_(p p' x) R_(p')`. -/
theorem pinBlock_pinKernel_comm {R : Matrix (X × Z) (X × Z) ℂ} (c : Matrix (Z × X) (X × Z) ℂ)
    (hdiag : ∀ p q, p ≠ q → ∀ a b, R (p, a) (q, b) = 0)
    (hR : ∀ z, R * rightPassMat c z = rightPassMat c z * R)
    (p p' x : X) (a s : Z) :
    ∑ b, R (p, a) (p, b) * pinKernel c p p' x b s = ∑ b, pinKernel c p p' x a b * R (p', b) (p', s) := by
  have e := congrFun (congrFun (hR (Pi.single x 1)) (p, a)) (p', s)
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [Finset.sum_eq_single p (fun q _ hq => Finset.sum_eq_zero fun b _ => by
      rw [hdiag p q (Ne.symm hq), zero_mul]) (fun hn => absurd (Finset.mem_univ _) hn)] at e
  rw [Finset.sum_eq_single p' (fun q _ hq => Finset.sum_eq_zero fun b _ => by
      rw [hdiag q p' hq, mul_zero]) (fun hn => absurd (Finset.mem_univ _) hn)] at e
  simp only [rightPass_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at e
  exact e

end Generic

end SymPlGH.Evaluation.Odd.Codes
