module

public import PlanarHom.MixedEvaluationFieldMap
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPlanarHomMixedRawPrinter

/-!
# Coefficient transport for graph-code values

A ring map commutes with the checked local graph sum and with the source's
one-matrix mixed-language sum. This is the semantic part of fixed-field
answer transport; the costed coordinate program is separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators
open PlanarHom.Complexity

/-- Graph evaluation commutes with a coefficient ring homomorphism. -/
theorem value_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} (φ : R →+* S) (M : Fin d → Fin d → R) (code : Code) :
    value (fun i j => φ (M i j)) code = φ (value M code) := by
  simp only [value_eq_sum, map_sum, map_prod]

end SymPlGH.Problem.GraphMatrix
