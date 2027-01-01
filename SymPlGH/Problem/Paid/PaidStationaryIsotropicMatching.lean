module

public import SymPlGH.Problem.StationaryIsotropicChargedCross
public import SymPlGH.Problem.Paid.PaidSelectorEquivalence

/-!
# The selected fine matching at zero distance

The output compares the original column label with the exact affine
coordinate chosen in the original row block. The query retains the
placed return, all original marks, and the original number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.TypedPendant
open PlanarHom.Boolean
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains PlanarHom.FiniteLanguageAliases
open SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q kL kR m u : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {A : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}
  {X Y : Type} {queryBits : SymPlGH.BitEncoding X} {answerBits : SymPlGH.BitEncoding Y} {oracle : X → Y}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

variable (atlas : StationaryFineHadamardAtlas H A left home right opposite d coord rho leftRoot)

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas
