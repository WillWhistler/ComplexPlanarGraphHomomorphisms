module

public import PlanarHom.MaterializedFieldListMachines
public import PlanarHom.OccurrencePfaffianListPrimitives
public import SymPlGH.Statement.ComplexUnaryExtension

/-!
# Exact field coefficients for an original reference cut

The fixed boundary functional and the finitely many instruction
scales can be represented together. The original graph oracle
continues to use the supplied source field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarCounting.Statement
open scoped BigOperators

variable {I : Type} [Fintype I] {instructions : ℕ}

/-- Use one exact extension for all fixed reference coefficients and
instruction factors. -/
theorem exists_exact_referenceCoefficients (E : ExactFieldPresentation) (complex : Qbar →+* ℂ)
    (coefficient : I → ℂ) (factors : Fin instructions → ℂ)
    (algebraicCoefficients : ∀ i, IsAlgebraic ℚ (coefficient i))
    (algebraicFactors : ∀ i, IsAlgebraic ℚ (factors i)) :
    ∃ (R : ExactFieldPresentation) (old : E.K →ₐ[ℚ] R.K) (weight : I → R.K) (step : Fin instructions → R.K),
      (∀ x, R.intoQbar (old x) = E.intoQbar x) ∧
      (∀ i, complex (R.intoQbar (weight i)) = coefficient i) ∧
      (∀ j, complex (R.intoQbar (step j)) = factors j) := by
  let coord := Fintype.equivFin I
  obtain ⟨R,old,weights,steps,old_read,weightRead,stepRead⟩ :=
    E.exists_extension_for_complex_unaries (q := 1) complex
      (fun i _ => coefficient (coord.symm i)) (fun j _ => factors j)
      (fun i _ => algebraicCoefficients (coord.symm i)) (fun j _ => algebraicFactors j)
  refine ⟨R,old,(fun i => weights (coord i) 0),(fun j => steps j 0),old_read,?_,fun j => stepRead j 0⟩
  intro i
  exact (weightRead (coord i) 0).trans (congrArg coefficient (coord.symm_apply_apply i))

variable {E R : ExactFieldPresentation} (old : E.K →ₐ[ℚ] R.K) (weight : I → R.K)

variable (complex : Qbar →+* ℂ) (coefficient : I → ℂ)
variable (step : Fin instructions → R.K) (factors : Fin instructions → ℂ)

end SymPlGH
