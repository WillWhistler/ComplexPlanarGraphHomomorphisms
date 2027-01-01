module

public import SymPlGH.Core.PositiveSpectralTorusRelation
public import SymPlGH.Problem.Actual.ActualCrossCone

/-!
# Spectral quotients of the actual cross cone

An exact positive spectral path specifies a polynomial family of
cross tables. If its positive-power samples lie in the actual
cross cone closure, the exponent-zero table divided by the top
spectral table satisfies the saturated actual relations. Both
tables must have full support.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH.TypedPendant SymPlGH
open scoped Classical

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- If a polynomial path in eigenvalues with real values in `(0, 1]` stays in the closure of the
    actual binary cone at every positive power, the ratio of its values at `1` and at the spectral
    projection respects the actual cross relations. -/
theorem respectsActualCrossRelations_of_positiveSpectralPath
    {s t shore : Fin 2} (large : 1 < Fintype.card (Dom shore))
    {J : Type} [Fintype J] (eig : J → Qbar) (ρ : J → ℝ) (embed : Qbar →+* ℂ)
    (read : ∀ j, embed (eig j) = (ρ j : ℂ))
    (positive : ∀ j, 0 < ρ j) (bounded : ∀ j, ρ j ≤ 1)
    (coordinate : Dom s × Dom t → MvPolynomial J Qbar)
    (samples : ∀ n : ℕ,
      polynomialTupleMap coordinate (fun j => eig j ^ (n+1)) ∈
        polynomialClosure (D.actualBinaryCone s t))
    (original projected : Dom s × Dom t → Qbarˣ)
    (atZero : polynomialTupleMap coordinate (fun _ => 1) = fun i => (original i : Qbar))
    (atTop : polynomialTupleMap coordinate (fun j => if eig j = 1 then 1 else 0) =
      fun i => (projected i : Qbar)) :
    D.RespectsActualCrossRelations (original / projected) := by
  obtain ⟨n, nPositive, uniform⟩ := D.exists_uniform_actualBinaryCone_exponent (s := s) (t := t) large
  intro e torsion
  exact torusCharacter_div_eq_one_of_positivePowerPolynomialMap eig ρ embed read positive bounded
    coordinate (D.actualBinaryCone s t) samples original projected atZero atTop e nPositive
    (uniform e torsion)

end SymPlGH.TwoSorted.TwinPhaseCompletionData
