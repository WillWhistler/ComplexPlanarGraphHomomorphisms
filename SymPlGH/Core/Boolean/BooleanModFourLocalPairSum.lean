module

public import SymPlGH.Core.Boolean.BooleanModFourPivotSums

/-!
# Pair-block sum after earlier diagonal pivots

After a diagonal pivot, the original ambient polar form need not be
alternating. A later pair step only needs zero diagonal on its two
pivot vectors. The finite-sum factorization below states exactly
those local hypotheses.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}

/-- A local zero-diagonal hyperbolic pair is orthogonal to its
explicit remainder, even if the ambient form is nonalternating. -/
theorem BooleanModFourQuadratic.local_pair_remainder_orthogonal
    (Q : BooleanModFourQuadratic C)
    (u v x : V)
    (huu : C u u = 0)
    (hvv : C v v = 0)
    (huv : C u v = 1) :
    C u (alternatingPairRemainder C u v x) = 0 ∧
      C v (alternatingPairRemainder C u v x) = 0 := by
  have hvu : C v u = 1 := by
    rw [← Q.polar_symmetric u v]
    exact huv
  constructor
  · simp [alternatingPairRemainder,
      alternatingPairPart, huu, huv,
      ← Q.polar_symmetric u x]
  · simp [alternatingPairRemainder,
      alternatingPairPart, hvv, hvu,
      ← Q.polar_symmetric v x]

end SymPlGH.Core
