module

public import SymPlGH.Problem.DoubleDiamondStochastic
public import SymPlGH.Statement.QbarConjugation

/-!
# Algebraic coefficients of the entry pinching

The normalized kernel is the algebraic squared norm of the four-row
correlation. Algebraic conjugation gives the exact coefficient
before any field extension for interpolation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix SymPlGH.Bridge SymPlGH.Statement
open scoped Classical Matrix BigOperators

variable {C : Type} [Fintype C]

def algebraicFourRow (A : Matrix C C Qbar) (p r : C × C) : Qbar :=
  ∑ j, A p.1 j * qbarConj (A p.2 j) * qbarConj (A r.1 j) * A r.2 j

/-- The ordered entry operator with exact algebraic coefficients. -/
def algebraicDoubleDiamondPinching (A : Matrix C C Qbar) : Matrix (C × C) (C × C) Qbar :=
  fun p r => ((Fintype.card C : Qbar)^3)⁻¹ * (algebraicFourRow A p r * qbarConj (algebraicFourRow A p r))

/-- Under the complex embedding, the algebraic double diamond pinching of `A` is the real double
    diamond pinching of the embedded matrix, viewed as a complex matrix. -/
theorem algebraicDoubleDiamondPinching_map (A : Matrix C C Qbar) :
    (algebraicDoubleDiamondPinching A).map qbarComplexEmbedding =
      (doubleDiamondPinching (A.map qbarComplexEmbedding)).map Complex.ofRealHom := by
  ext p r
  have read : qbarComplexEmbedding (algebraicFourRow A p r) = ∑ j, qbarComplexEmbedding (A p.1 j) *
      star (qbarComplexEmbedding (A p.2 j)) * star (qbarComplexEmbedding (A r.1 j)) *
      qbarComplexEmbedding (A r.2 j) := by
    simp only [algebraicFourRow,map_sum,map_mul,qbarConj_embed]
  simp only [Matrix.map_apply,algebraicDoubleDiamondPinching,doubleDiamondPinching,
    map_mul,map_inv₀,map_pow,map_natCast,qbarConj_embed,read]
  congr 1
  exact Complex.mul_conj _

end SymPlGH.TwoSorted
