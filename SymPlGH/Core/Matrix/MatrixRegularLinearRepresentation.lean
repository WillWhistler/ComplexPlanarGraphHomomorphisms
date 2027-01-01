module

public import SymPlGH.Core.Matrix.MatrixRegularFiniteEquationOrbitSpace
public import SymPlGH.Core.Matrix.MatrixRegularAffinePresentation
public import SymPlGH.Core.Matrix.MatrixUnitPolynomialTopology
public import SymPlGH.Core.Matrix.MatrixDetLocalizedRegularGenerators
public import SymPlGH.Core.NormalLineOrbitKernel
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Regular coefficients of linear representations

We call a finite-dimensional linear representation regular when each
vector/covector coefficient is a determinant-localized regular
function on the rational matrix group. This interface is stable
under inversion and passage to an invariant subspace. It gives the
coefficient hypothesis needed by the same-field kernel model.
-/

@[expose] public section

namespace SymPlGH

variable {K X V : Type*} [Field K] [Infinite K]
  [Fintype X] [DecidableEq X]
  [AddCommGroup V] [Module K V]

/-- Every matrix coefficient of a representation is a regular
function on the original matrix group. -/
def MatrixRegularLinearRepresentation
    (G : Subgroup (Matrix X X K)ˣ)
    (representation : G →* (V ≃ₗ[K] V)) : Prop :=
  ∀ vector : V, ∀ functional : V →ₗ[K] K,
    MatrixDetLocalizedRepresentable G
      (fun g => functional (representation g vector))

end SymPlGH
