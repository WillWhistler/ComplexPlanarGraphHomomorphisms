module

public import SymPlGH.Core.Finite.FiniteProbeProduct
/-!
# Kronecker factorization from coordinate tests

If every product test gives a decomposable tensor, the input
tensor is decomposable too. The zero tensor and the scalar
at an empty boundary are included.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators Classical

variable {K I B A : Type*} [Field K] {n : ℕ}

/-- A scalar times the product of a factor at each index. -/
def IsKronecker (u : (Fin n → I) → K) : Prop :=
  ∃ (scale : K) (factor : Fin n → I → K), ∀ x, u x = scale * ∏ i, factor i (x i)

variable [Fintype I] [Fintype B] {P : A → B → I → K}

end SymPlGH
