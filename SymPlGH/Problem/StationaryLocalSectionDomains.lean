module

public import SymPlGH.Problem.StationaryLocalSection
public import SymPlGH.Problem.Paid.PaidTaggedComponentQuery
public import SymPlGH.Problem.Qrim.QrimPlacedCoverage
/-!
# The actual classes and widths of a stationary local section

The support of the original return names the row blocks. The column
selection uses the original dual quotient, and all fibre sizes are
computed from the same physical and fine numberings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube)
open scoped Classical

variable {F : ExactFieldPresentation} {l r q kL kR : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {B : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}

local notation "Dom" => crossDomains l r

variable (atlas : StationaryFineHadamardAtlas H B left home right opposite d coord rho leftRoot)

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas
