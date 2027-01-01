module

public import SymPlGH.Statement.QbarConjugation
public import Mathlib.Analysis.Complex.Basic

/-!
# Exact modulus and phase in the algebraic closure

At the chosen complex embedding, the positive square root of
the conjugate square is algebraic. Its modulus and normalized
phase are multiplicative maps with zero.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Statement

open SymPlGH.Bridge

theorem exists_qbar_complexNorm (z : Qbar) :
    ∃ a : Qbar, qbarComplexEmbedding a = (‖qbarComplexEmbedding z‖ : ℂ) := by
  obtain ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (z * qbarConj z) (by decide : 0 < 2)
  have square : qbarComplexEmbedding u ^ 2 = (‖qbarComplexEmbedding z‖ : ℂ) ^ 2 := by
    rw [← map_pow, h, map_mul, qbarConj_embed, Complex.star_def]
    exact Complex.mul_conj' _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp square with eq | neg
  · exact ⟨u,eq⟩
  · exact ⟨-u, by rw [map_neg,neg,neg_neg]⟩

/-- Exact modulus at the fixed embedding. -/
def qbarComplexNorm : Qbar →*₀ Qbar where
  toFun z := (exists_qbar_complexNorm z).choose
  map_one' := by
    apply qbarComplexEmbedding.injective
    change qbarComplexEmbedding (exists_qbar_complexNorm 1).choose = qbarComplexEmbedding 1
    rw [(exists_qbar_complexNorm 1).choose_spec, map_one, norm_one, Complex.ofReal_one]
  map_zero' := by
    apply qbarComplexEmbedding.injective
    change qbarComplexEmbedding (exists_qbar_complexNorm 0).choose = qbarComplexEmbedding 0
    rw [(exists_qbar_complexNorm 0).choose_spec, map_zero, norm_zero, Complex.ofReal_zero]
  map_mul' x y := by
    apply qbarComplexEmbedding.injective
    change qbarComplexEmbedding (exists_qbar_complexNorm (x*y)).choose =
      qbarComplexEmbedding ((exists_qbar_complexNorm x).choose * (exists_qbar_complexNorm y).choose)
    rw [(exists_qbar_complexNorm (x*y)).choose_spec, map_mul, map_mul, (exists_qbar_complexNorm x).choose_spec,
      (exists_qbar_complexNorm y).choose_spec, norm_mul, Complex.ofReal_mul]

/-- The complex embedding sends the algebraic norm of an element to the complex absolute value of
    its image. -/
@[simp] theorem qbarComplexNorm_embed (z : Qbar) :
    qbarComplexEmbedding (qbarComplexNorm z) = (‖qbarComplexEmbedding z‖ : ℂ) :=
  (exists_qbar_complexNorm z).choose_spec

/-- Divide by the exact modulus. Division at zero gives zero. -/
def qbarComplexPhase : Qbar →*₀ Qbar where
  toFun z := z / qbarComplexNorm z
  map_zero' := zero_div _
  map_one' := by rw [map_one, div_one]
  map_mul' x y := by rw [map_mul, div_mul_div_comm]

/-- The complex embedding sends the algebraic phase of an element to its image divided by its
    absolute value. -/
@[simp] theorem qbarComplexPhase_embed (z : Qbar) :
    qbarComplexEmbedding (qbarComplexPhase z) =
      qbarComplexEmbedding z / (‖qbarComplexEmbedding z‖ : ℂ) := by
  change qbarComplexEmbedding (z / qbarComplexNorm z) = _
  rw [map_div₀, qbarComplexNorm_embed]

end SymPlGH.Statement
