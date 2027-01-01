module

public import SymPlGH.Problem.Planar.PlanarPottsSubsetExpansion
public import Mathlib.Logic.Relation
/-!
# Fixed-field planar Potts point values

The finite Fortuin–Kasteleyn identity is valid over any commutative
ring after the integer coefficients are mapped into that ring. This
is the exact value interface for a fixed algebraic point in E5. It
does not assert hardness at that point or an algorithm for encoding
its coordinates.
-/

@[expose] public section

namespace SymPlGH.Problem

open Polynomial

/-- Exact `q`-state Potts value at edge weight `v` in an arbitrary
commutative coefficient ring. -/
noncomputable def planarPottsQPointValue
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) : K :=
  (planarPottsQPolynomial q input).eval₂ (Int.castRingHom K) v

/-- The antiferromagnetic zero-temperature point is the exact
`q`-colouring count in every coefficient ring. -/
theorem planarPottsQPointValue_neg_one
    (K : Type*) [CommRing K]
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPointValue K q (-1) input =
      (planarQColouringCount q input : K) := by
  unfold planarPottsQPointValue
  have hneg : (Int.castRingHom K) (-1 : ℤ) = (-1 : K) := by
    simp
  rw [← hneg]
  rw [Polynomial.eval₂_at_apply]
  rw [planarPottsQPolynomial_eval_neg_one]
  simp

end SymPlGH.Problem
