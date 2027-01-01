module

public import SymPlGH.Reduction.EncodedFiniteQuery
public import SymPlGH.Bridge.Challenge.ChallengeReduction
public import SymPlGH.Problem.Planar.PlanarPottsAnchor

/-!
# Challenge and Potts reductions in the generic encoded currency

These adapters express, in the general encoded interface, a reduction whose
source is a planar Potts code and whose target is a planar Holant code.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Embed a challenge-target reduction in the general encoded currency. -/
def PlanarFiniteQuery.toEncodedFiniteQuery {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source) :
    EncodedFiniteQuery encodeBits encodeNat
      (encodePlaneInput P) (encodeValue P)
      source (planarHolantTarget P) where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound
  responseLengthBound :=
    P.responseLengthBound_of_queryLengthBound
      reduction.queries reduction.queryLengthBound

end SymPlGH.Bridge

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Embed a named planar Potts reduction in the general encoded currency. -/
def PlanarPottsFiniteQuery.toEncodedFiniteQuery
    {source : List Bool → ℕ}
    (reduction : PlanarPottsFiniteQuery source) :
    EncodedFiniteQuery encodeBits encodeNat
      encodePlanarPottsInput encodeNat
      source planarThreeColouringCount where
  toFiniteQuery := reduction.toFiniteQuery
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound
  responseLengthBound := reduction.responseLengthBound

end SymPlGH.Problem
