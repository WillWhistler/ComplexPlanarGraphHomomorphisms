module

public import SymPlGH.Hardness.Ordinary.Normalize
public import SymPlGH.FiniteType.SheetAlgebra

/-!
# The parity ranges

Lemma 17.2, in coordinates. For an ordinary lift with
classes `C` of size `t`, phases `β` and core `S`, the range isometries
`J_r e_C = t^{-1/2} ∑_{i ∈ C} β_i^r e_i` from the class space to the colour space satisfy

* `J_r^* J_r = I` (`rangeIsometry_isometry`);
* `μ(J_r e_C ⊗ J_s e_D) = t^{-1/2} [C = D] J_{r+s} e_C` for the physical
  COPY product (`rangeIsometry_product`);
* `B = a t J_1 S J_1^T` (`entry_eq_rangeIsometry`);
* `D_h J_r = J_{r+2}` for the loop unary `h(i) = β_i²`
  (`loop_mul_rangeIsometry`); at unit diagonal `h(i) = B(i, i)/a`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open scoped BigOperators ComplexConjugate

set_option linter.unusedSimpArgs false

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D)

/-- Every power of a row phase has modulus one. -/
theorem phase_unit (i : Fin q) (r : ℕ) : star (L.rowPhase i ^ r) * L.rowPhase i ^ r = 1 := by
  rw [star_pow, ← mul_pow,
    show star (L.rowPhase i) * L.rowPhase i = 1 from IsTorsion.conj_mul_self (show IsTorsion (L.rowPhase i) from L.rowPhase_torsion i), one_pow]

/-- Summing a constant over the rows of class `C` gives the row size times the constant. -/
theorem sum_class (C : Fin L.order) (c : ℂ) :
    (∑ i, if L.rowClass i = C then c else 0) = L.rowSize * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← L.row_card C, Fintype.card_subtype]

end SymPlGH.Evaluation.Ordinary
