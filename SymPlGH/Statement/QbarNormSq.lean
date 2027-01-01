module

public import SymPlGH.Statement.QbarConjugation

/-!
# Real algebraic values of conjugate products

The chosen embedding of `Qbar` into the complex numbers sends
`x * qbarConj x` to the nonnegative real number `normSq` of its image.
This supplies real-algebraic entries for exact nonnegative graph
homomorphism languages built from conjugate products.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Statement

open SymPlGH.Bridge

/-- The real value of a conjugate product is algebraic over `ℚ`. -/
theorem qbarConj_product_re_isAlgebraic (x : Qbar) :
    IsAlgebraic ℚ (qbarComplexEmbedding (x * qbarConj x)).re := by
  letI : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  let f : Qbar →ₐ[ℚ] ℂ :=
    IsAlgClosed.lift (R := ℚ) (S := Qbar) (M := ℂ)
  have halg : IsAlgebraic ℚ (qbarComplexEmbedding (x * qbarConj x)) := by
    change IsAlgebraic ℚ (f (x * qbarConj x))
    exact (Algebra.IsAlgebraic.isAlgebraic (x * qbarConj x)).algHom f
  have hreal :
      ((qbarComplexEmbedding (x * qbarConj x)).re : ℂ) =
        qbarComplexEmbedding (x * qbarConj x) := by
    simp only [map_mul, qbarConj_embed, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re]
  apply (isAlgebraic_algebraMap_iff
    (A := ℂ) RCLike.ofReal_injective).mp
  change IsAlgebraic ℚ
    ((qbarComplexEmbedding (x * qbarConj x)).re : ℂ)
  rw [hreal]
  exact halg

end SymPlGH.Statement
