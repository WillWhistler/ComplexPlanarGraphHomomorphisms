module

public import SymPlGH.Problem.Paid.PaidStationaryIsotropicMatching

/-!
# Coordinates of the paid fine matching

Translating the original cube by the selected quarter phase and
using its selected column numbering preserves the isotropic return.
The fine equivalence is then equality in the relabelled coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean PlanarHom.PrescribedDomains
open scoped Classical BigOperators Matrix
open Matrix

variable {F : ExactFieldPresentation} {l r q kL kR : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {A : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}

local notation "Dom" => crossDomains l r

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas
