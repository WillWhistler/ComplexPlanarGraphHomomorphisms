module

public import SymPlGH.Problem.StationaryChargedCross
public import PlanarHom.Boolean
public import Mathlib.Analysis.Complex.Basic
public import PlanarHom.BooleanTensorSpectral
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import SymPlGH.Problem.Source.SourceDomainMixedProductBatch
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.Planar.PlanarHomFieldPresentation
/-!
# The charged coupon of an isotropic return

The original row and column maps are the ones used to recover the
stationary coarse selector. Only the hidden row fibre is summed out.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StationaryFineHadamardAtlas

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open PlanarHom.Boolean
open PlanarHom.PrescribedDomains
open scoped Classical Matrix BigOperators

variable {F : ExactFieldPresentation} {l r q kL kR : ℕ}
  {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}
  {I J : Type} {H : Matrix (Fin q) (Fin q) ℂ} {A : Matrix J J ℝ}
  {left : Fin q → I} {home : I → Fin kL} {right : Fin q → J} {opposite : J → Fin kR}
  {d : Fin kL → ℕ} {coord : ∀ b, {i : I // home i = b} ≃ Cube (d b)}
  {rho : ∀ b, Fin (d b) → ℝ} {leftRoot : Fin kL → Fin q}

local notation "Dom" => crossDomains l r
local notation "Colour" => Fin (l+r)

end SymPlGH.TwoSorted.StationaryFineHadamardAtlas

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean
open scoped BigOperators

end SymPlGH.TwoSorted
