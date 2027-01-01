module

public import SymPlGH.Problem.Paid.PaidStationaryFineAtlas
public import SymPlGH.Problem.RestrictedStationaryHadamard
public import PlanarHom.BooleanMatrix

/-!
# The physical section of the stationary fine atlas

Fix a left support block and an opposite Q class. The host
Hadamard factor becomes a phase of the physical row, and the
remaining Walsh entry uses the given cube coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TypedPendant
open PlanarHom.Boolean (Cube character character_zero character_unitBit character_symm tensor tensor_pos tensor_isUnit
    unitBit)
open Matrix
open scoped BigOperators Classical Matrix

variable {F : ExactFieldPresentation} {l r q kL kR : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {B : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}

local notation "Dom" => crossDomains l r

/-- The colours of a row support block and an opposite Q class. -/
abbrev PhysicalRows (D : TwinPhaseCompletionData F l r q q) (tag : Fin 2)
    (left : Fin q → I) (home : I → Fin kL) (b : Fin kL) :=
  {x : Dom tag // home (left (D.quotientClass x.val)) = b}

variable (atlas : StationaryFineHadamardAtlas H B left home right opposite d coord rho leftRoot)
  (b : Fin kL) (g : Fin kR)

/-- The cube coordinate of a physical row. -/
def sectionRow (x : PhysicalRows D tag left home b) : Cube (d b) :=
  coord b ⟨left (D.quotientClass x.val.val),x.property⟩

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas
