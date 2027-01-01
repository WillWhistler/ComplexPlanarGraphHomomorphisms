/-
Adapted from `planar-homomorphisms-lean/PlanarHom/FiniteJointSourceAvailability.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.UnitBackgroundLanguage

/-! Joint availability of every finite family through a common source problem. -/

@[expose] public section

noncomputable section
namespace PlanarHom.AlgebraicProductInterpolation.RealLanguage
open Complexity
variable {q : ℕ}

/-- Genuine base-language joint availability. This must be proved by the
application's source compiler; singleton availability is not a substitute. -/
def FiniteJointSourceAvailable
    (S : Set (Matrix (Fin q) (Fin q) ℝ))
    (hS : ∀ M ∈ S, ∀ i j, IsAlgebraic ℚ (M i j)) (P : PromiseProblem) : Prop :=
  ∀ s, ∀ F : Fin s → Matrix (Fin q) (Fin q) ℝ, ∀ hF : ∀ l, F l ∈ S,
    Nonempty (PromisePolyTimeTuringReduction
      (unitLanguage F (fun l => hS (F l) (hF l))).problem P)


end PlanarHom.AlgebraicProductInterpolation.RealLanguage
