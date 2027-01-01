module

public import SymPlGH.Problem.StationaryAnchoredHostHadamard
public import SymPlGH.Problem.Paid.PaidStationaryBooleanSquares
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Problem.FirstWalshIsometry
public import SymPlGH.Problem.Tied.TiedBinaryKernel
public import SymPlGH.Problem.DoubleDiamondStochastic
public import SymPlGH.Core.Matrix.MatrixStochasticSpectralLimit
public import SymPlGH.Core.Matrix.MatrixClassAverageRange
public import SymPlGH.Problem.DoubleDiamondStationaryFrame
public import PlanarHom.Boolean
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Normed
public import SymPlGH.Problem.Paid.PaidRatioFirstPinchedAtlas
public import SymPlGH.Problem.OppositeDiamondSupportBound
public import SymPlGH.Problem.RestrictedStationaryHadamard
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
/-!
# The fine atlas of the original paid stationary return

Both Hadamard tables and all Walsh labels use the same original
rows and columns. The opposite binary is the single jointly paid
return for every support block, and determines the axis alignment.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube character tensor)
open Matrix
open scoped Classical Matrix

/-- A fine atlas on the original colours with the original left
support chart fixed. The two Hadamard factors are literal fragments
of that same matrix at the selected original roots. -/
structure StationaryFineHadamardAtlas {q kL kR : ℕ} {I J : Type}
    (H : Matrix (Fin q) (Fin q) ℂ) (B : Matrix J J ℝ)
    (left : Fin q → I) (home : I → Fin kL) (right : Fin q → J) (opposite : J → Fin kR)
    (d : Fin kL → ℕ) (coord : ∀ b, {i : I // home i = b} ≃ Cube (d b))
    (rho : ∀ b, Fin (d b) → ℝ) (leftRoot : Fin kL → Fin q) where
  rightRoot : Fin kR → Fin q
  rightRootAt : ∀ g, opposite (right (rightRoot g)) = g
  number : ∀ g b, {j : J // opposite j = opposite (right (rightRoot g))} ≃ Cube (d b)
  origin : ∀ g b, number g b ⟨right (rightRoot g),rfl⟩ = (fun _ => false)
  leftFine : ∀ i : I, Fin kR ≃ {a : Fin q // left a = i}
  rightFine : ∀ j : J, Fin kL ≃ {a : Fin q // right a = j}
  leftHadamard : ∀ i, (Matrix.of fun u g : Fin kR => H (leftFine i u).val (rightRoot g)).IsHadamard
  rightHadamard : ∀ j, (Matrix.of fun b t : Fin kL =>
    diamondColumnPhase H (rightFine j t).val (rightRoot (opposite j)) (leftRoot b)).IsHadamard
  oppositeMetric : ∀ g b (i j : {v : J // opposite v = opposite (right (rightRoot g))}),
    B i.val j.val = B (right (rightRoot g)) (right (rightRoot g)) *
      tensor (fun h => (1-rho b h)/(1+rho b h)) (number g b i) (number g b j)
  axisAlignment : ∀ g b b', ∃ p : Fin (d b) ≃ Fin (d b'),
    (∀ i, rho b i = rho b' (p i)) ∧ ∀ j i, number g b' j (p i) = number g b j i
  entry : ∀ a j : Fin q,
    let b := home (left a)
    let g := opposite (right j)
    H a j = H a (rightRoot g) * diamondColumnPhase H j (rightRoot g) (leftRoot b) *
      Complex.ofReal (character (number g b ⟨right j,(rightRootAt g).symm⟩) (coord b ⟨left a,rfl⟩))

namespace TwinPhaseCompletionData.PaidQuotientPump

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement SymPlGH.Core

variable {F : ExactFieldPresentation} {l r q : ℕ}
variable {D : TwinPhaseCompletionData F l r q q} {tag : Fin 2}

end TwinPhaseCompletionData.PaidQuotientPump

end SymPlGH.TwoSorted
