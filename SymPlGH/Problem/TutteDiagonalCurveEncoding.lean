module

public import SymPlGH.Problem.Finite.FiniteMultigraphPathSegments
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import SymPlGH.Problem.TutteDiagonalStretchAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import SymPlGH.Problem.Finite.FiniteMultigraphGraphicRankBounds
public import SymPlGH.Problem.Planar.PlanarPottsSeriesGroupBridge
public import SymPlGH.Problem.Planar.PlanarPottsPolynomial
public import SymPlGH.Source.FinitePairing
public import SymPlGH.Problem.Planar.PlanarPottsCanonicalOrbitGraph
public import SymPlGH.Problem.Finite.FiniteMultigraphSeriesRank
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Source.FiniteRelationBridge
public import SymPlGH.Problem.Planar.PlanarPottsSubsetExpansion
public import Mathlib.Logic.Relation
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient
public import SymPlGH.Statement.EncodingSize
public import SymPlGH.Bridge.Challenge.ChallengeEncoding
public import Mathlib.Tactic

/-!
# Canonical signed-coefficient words for the diagonal curve oracle

The output value is the whole integer polynomial `T_G(t,t)`. This
module fixes its coefficient-list answer and begins the explicit
response-length estimate. It makes no claim about a fixed scalar point.
-/

@[expose] public section

namespace SymPlGH.Problem

open Polynomial
open SymPlGH.Statement
open SymPlGH.Bridge
open EdgeOccurrenceGraph

/-- Canonical low-to-high coefficient vector, including `[0]` for zero. -/
def diagonalCurveCoefficients (polynomial : Polynomial ℤ) : List ℤ :=
  List.ofFn (fun index : Fin (polynomial.natDegree + 1) =>
    polynomial.coeff index.val)

/-- The coefficient list of an integer polynomial has length its degree plus one. -/
@[simp] theorem diagonalCurveCoefficients_length
    (polynomial : Polynomial ℤ) :
    (diagonalCurveCoefficients polynomial).length =
      polynomial.natDegree + 1 := by
  simp [diagonalCurveCoefficients]

end SymPlGH.Problem
