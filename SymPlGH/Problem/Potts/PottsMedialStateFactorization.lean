module

public import SymPlGH.Core.TwoUnitCupCapMatrix
public import SymPlGH.Problem.Potts.PottsMedialOrbitLabelSum
public import SymPlGH.Problem.Planar.PlanarPottsPartialBoundarySupport
public import SymPlGH.Source.GeneratedComponentProductOrbit
public import SymPlGH.Problem.Planar.PlanarPottsSubsetExpansion
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import SymPlGH.Problem.Finite.FiniteMultigraphGraphicRankBounds
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Source.Map.MapPermutations
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Problem.Planar.PlanarPottsFixedFieldPoint
public import SymPlGH.Problem.Planar.PlanarPottsPolynomial
public import SymPlGH.Source.FinitePairing
public import Mathlib.Tactic

/-!
# Paired-dart factorization of a medial smoothing state

The source edge pairing divides the dart product into one two-factor
contribution per undirected edge. This is the combinatorial step in
identifying a selected tensor expansion term with the loop network.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Source.FinitePairing
open SymPlGH.Source.Permutation
open scoped Classical BigOperators

/-- The equality-wire factor of one dart in a selected state. -/
private noncomputable def wireFactor
    {K : Type} [CommSemiring K] {d u : ℕ}
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (label : Fin input.val.dartCount → (Fin u → Fin d))
    (dart : Fin input.val.dartCount) : K :=
  if label
      ((input.val.rotationPermutation input.property.1 *
        planarPottsPartialPairing input.val input.property.1
          selected) dart) = label dart then 1 else 0

end SymPlGH.Problem
