module

public import SymPlGH.Statement.QbarNormSq
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import PlanarHom.UnitBackgroundLanguage

/-!
# The real language of a conjugate Schur square

An exact field whose conjugation agrees with its chosen complex
embedding gives a real-algebraic, nonnegative interaction by multiplying
each matrix entry by its conjugate. The real language has unit vertex
weights and retains the original colour domain.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open PlanarHom.AlgebraicProductInterpolation
open SymPlGH.Statement
open SymPlGH.Bridge

private theorem intoQbar_conj_of_complexCompatibility
    (F : ExactFieldPresentation)
    (conj : F.K →+* F.K)
    (hconj : ∀ x, F.complexEmbedding (conj x) =
      star (F.complexEmbedding x)) (x : F.K) :
    F.intoQbar (conj x) = qbarConj (F.intoQbar x) := by
  apply qbarComplexEmbedding.injective
  simpa only [ExactFieldPresentation.complexEmbedding,
    RingHom.comp_apply, qbarConj_embed] using hconj x

theorem conjugateProduct_realAlgebraic
    (F : ExactFieldPresentation)
    (conj : F.K →+* F.K)
    (hconj : ∀ x, F.complexEmbedding (conj x) =
      star (F.complexEmbedding x)) (x : F.K) :
    IsAlgebraic ℚ (F.complexEmbedding (x * conj x)).re := by
  have hc := intoQbar_conj_of_complexCompatibility F conj hconj x
  change IsAlgebraic ℚ
    (qbarComplexEmbedding (F.intoQbar (x * conj x))).re
  rw [map_mul, hc]
  exact qbarConj_product_re_isAlgebraic (F.intoQbar x)

/-- The real-algebraic unit-background language of entrywise
conjugate products in a fixed exact presentation. -/
def conjugateSchurRealLanguage {q : ℕ}
    (F : ExactFieldPresentation)
    (B : SymmetricInteraction F.K q)
    (conj : F.K →+* F.K)
    (hconj : ∀ x, F.complexEmbedding (conj x) =
      star (F.complexEmbedding x)) : RealLanguage q 1 0 :=
  RealLanguage.unitLanguage
    (fun _ i j => (F.complexEmbedding (B.table i j * conj (B.table i j))).re)
    (fun _ i j => conjugateProduct_realAlgebraic F conj hconj (B.table i j))

/-- The real language of a conjugate Schur square has unit weights. -/
@[simp] theorem conjugateSchurRealLanguage_weights {q : ℕ}
    (F : ExactFieldPresentation)
    (B : SymmetricInteraction F.K q)
    (conj : F.K →+* F.K)
    (hconj : ∀ x, F.complexEmbedding (conj x) =
      star (F.complexEmbedding x)) (i : Fin q) :
    (conjugateSchurRealLanguage F B conj hconj).weights i = 1 := rfl

end SymPlGH.GHStatement
