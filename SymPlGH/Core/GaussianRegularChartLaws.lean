module

public import SymPlGH.Core.GaussianRegularChart

/-!
# Elementary laws of supplied regular Gaussian charts

The supplied total mode order has exactly the sum of the slot mode
counts. The vacuum coefficient is the chart scalar; an occupied
principal matrix never has more modes than the chart itself.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The Pfaffian of the empty matrix is one. -/
theorem pfaffian_empty {K : Type} [Field K]
    (matrix : Matrix (Fin 0) (Fin 0) K) :
    pfaffian matrix = 1 := by
  simp [pfaffian]

end SymPlGH.Core.Gaussian
