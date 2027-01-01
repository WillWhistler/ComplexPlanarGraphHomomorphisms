module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerNode

/-!
# The size of a node family is at most the rank of the corner

Lemma 15.24 (`rank ω(D_I)` is polynomial in `N`; a right `R`-module with multiplicities `r_β` has dimension
the sum of `r_β d_β`, so the ordinary dimension of `D_I T_I` is polynomial).

A right-linear map `X : R → F(T)` is determined by its value `X(1)` (`rightLin_eq_extend`), and the value of `𝔇 X`
is `𝔇` applied to the value of `X`. So independent right-linear maps fixed by `𝔇` have independent values in the
range of `𝔇`: **a node family with independent members has at most `rank 𝔇` members** (`card_le_rank_of_fixed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RightLinVec
open scoped BigOperators Kronecker

namespace RightLinVec

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)
variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
/-- The value of `Pm X` is `Pm` applied to the value of `X`. -/
theorem value_mul (Pm : Matrix (R.Reg × Y) (R.Reg × Y) L.K) (X : Matrix (R.Reg × Y) (R.Reg × Unit) L.K) :
    value (Pm * X) = Pm *ᵥ value X := by
  funext p
  simp only [value, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end RightLinVec

end SymPlGH.Evaluation.Odd.Record
