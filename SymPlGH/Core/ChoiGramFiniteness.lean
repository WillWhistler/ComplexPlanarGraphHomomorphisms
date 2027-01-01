module

public import SymPlGH.Core.AdjacentGramChoi
public import SymPlGH.Core.ChannelReadoutProjection

/-!
# Finite normalized Grams from finite Choi operators

Reshuffling the coefficients is invertible. A finite set of Choi
operators up to nonzero scaling yields finitely many trace-one
Gram matrices.
-/

@[expose] public section

namespace SymPlGH

open scoped Matrix

variable {K X Y : Type*} [Field K] [Fintype X] [Fintype Y]

/-- Finite scaled Choi operators determine finitely many trace-one
Grams. The normalizing scalar can vary between Gram matrices. -/
theorem finite_normalized_adjacentGrams_of_finiteChoi
    (grams : Set (Matrix (X × Y) (X × Y) K))
    (operators : Set (Matrix (Y × Y) (X × X) K)) (finite : operators.Finite)
    (normalized : ∀ R ∈ grams, R.trace = 1)
    (presented : ∀ R ∈ grams, ∃ c : K, c ≠ 0 ∧ c • adjacentChoiOperator R ∈ operators) :
    grams.Finite := by
  let matrixOf (T : Matrix (Y × Y) (X × X) K) : Matrix (X × Y) (X × Y) K :=
    Matrix.of fun p q => T (p.2,q.2) (p.1,q.1)
  have rays : (projectiveRay K '' grams).Finite := by
    apply ((finite.image matrixOf).image (projectiveRay K)).subset
    rintro _ ⟨R, hR, rfl⟩
    obtain ⟨c, hc, hT⟩ := presented R hR
    have recover : matrixOf (c • adjacentChoiOperator R) = c • R := by
      ext p q
      rfl
    refine ⟨matrixOf (c • adjacentChoiOperator R), Set.mem_image_of_mem _ hT, ?_⟩
    rw [recover, projectiveRay_smul_nonzero K c hc]
  exact finite_of_projectiveRays_with_fixed_functional grams rays
    (Matrix.traceLinearMap (X × Y) K (α := K)) 1 one_ne_zero normalized

end SymPlGH
