module

public import SymPlGH.Problem.ChargedCrossFiniteQuery
public import SymPlGH.Problem.StationaryLocalSectionDomains
public import SymPlGH.Problem.Paid.PaidStationaryFineAtlas
public import SymPlGH.Problem.Odd.OddStarHadamard
/-!
# Exact charged coupon in the original local atlas

The source unary cancels the row phase at the chosen odd current.
The paid projector averages over the physical twins and fine rows
at the same cube coordinate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Boolean (Cube character)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q kL kR : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {A : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

variable (atlas : StationaryFineHadamardAtlas H A left home right opposite d coord rho leftRoot)
  (b : Fin kL) (g : Fin kR)

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas
