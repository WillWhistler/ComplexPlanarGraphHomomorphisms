module

public import SymPlGH.Core.PositivePowerPolynomialIrreducible
public import SymPlGH.Problem.AllOnesFrameComponent
public import SymPlGH.Problem.SymmetricPositiveBinaryPayment
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.Public.PublicMixedFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import SymPlGH.Problem.SymmetricUnaryPayment
public import SymPlGH.Problem.Graph.GraphConjugateTables
public import SymPlGH.Core.AffinePolynomialTopology
public import Mathlib.Algebra.Polynomial.Roots
public import SymPlGH.Problem.AllOnesComponentGenerators
public import SymPlGH.Problem.Twin.TwinSplitMomentGauge
public import SymPlGH.Core.Finite.FiniteRootOfUnityNumberField
public import PlanarHom.RectangularConstantFourierMode
/-!
# One physical chart for the positive symmetric tests

Each cube chart is described by closed monomial equations.
Positive symmetric tests form a Hadamard family, so its affine
closure is irreducible. The finite cover of the tests therefore
uses a single physical chart throughout.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement.TwinSplitDatum

open SymPlGH SymPlGH.TwoSorted MvPolynomial
open PlanarHom.Boolean (Cube tensor tensor_diag tensor_unitBit unitBit W)
open scoped Classical BigOperators Matrix

variable {q m d k : ℕ} {P : Presentation q}

private abbrev Coordinate := Fin q × Fin q

def disagreements (e : Fin q ≃ Fin k × Cube d) (i j : Fin q) : Finset (Fin d) :=
  Finset.univ.filter fun h => (e i).2 h ≠ (e j).2 h

theorem tensor_read (e : Fin q ≃ Fin k × Cube d) (ρ : Fin d → ℝ) (i j : Fin q) :
    tensor ρ (e i).2 (e j).2 = ∏ h ∈ disagreements e i j, ρ h := by
  first | rw [tensor, disagreements, Finset.prod_filter] | (rw [tensor]; dsimp only; rw [disagreements, Finset.prod_filter])
  apply Finset.prod_congr rfl
  intro h _
  by_cases same : (e i).2 h = (e j).2 h <;> simp [W, same]

variable (D : TwinSplitDatum P m) [Nonempty (Fin q)]

end SymPlGH.GHStatement.TwinSplitDatum
