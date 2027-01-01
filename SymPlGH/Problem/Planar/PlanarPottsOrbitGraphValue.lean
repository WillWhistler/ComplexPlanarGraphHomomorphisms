module

public import SymPlGH.Problem.Planar.PlanarPottsFixedFieldPoint
public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import SymPlGH.Source.Map.MapPermutations
public import SymPlGH.Source.Permutation.PermutationInvariantColouring
public import SymPlGH.Problem.GraphMatrix.GraphMatrixCSP

/-!
# Potts point value on graph vertices

The map's vertex rotations identify its darts into spin sites. This
file transfers the fixed-field Potts value to independent assignments
on those rotation orbits, then identifies that sum with a fixed-matrix
graph value. Printing the quotient graph with a polynomial-time
program is a separate step.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Statement
open Polynomial
open scoped Classical BigOperators

/-- One fixed Potts edge interaction. -/
def pottsPointMatrix {K : Type*} [CommRing K]
    {q : ℕ} (v : K) (first second : Fin q) : K :=
  if first = second then 1 + v else 1

/-- The fixed-field Potts point is exactly a product of local matrix
weights summed over spins on vertex-rotation orbits. Parallel edges
remain separate factors, while loops contribute diagonal factors. -/
theorem planarPottsQPointValue_eq_vertexOrbitSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      ∑ spin : Permutation.OrbitQuotient
          (input.val.rotationPermutation input.property.1) → Fin q,
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          pottsPointMatrix v
            (spin ⟦dart⟧)
            (spin ⟦input.val.pairing dart⟧) := by
  classical
  let rotation := input.val.rotationPermutation input.property.1
  have hfactor
      (colour : Fin input.val.dartCount → Fin q)
      (dart : Fin input.val.dartCount) :
      (planarPottsQEdgePolynomial q input.val colour dart).eval₂
        (Int.castRingHom K) v =
        pottsPointMatrix v (colour dart)
          (colour (input.val.pairing dart)) := by
    by_cases hmono :
        colour (input.val.pairing dart) = colour dart
    · have heq : colour dart = colour (input.val.pairing dart) :=
        hmono.symm
      simp only [planarPottsQEdgePolynomial, ite_eq_left hmono,
        Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_X, pottsPointMatrix, ite_eq_left heq]
    · have hneq : colour dart ≠ colour (input.val.pairing dart) :=
        Ne.symm hmono
      simp only [planarPottsQEdgePolynomial, ite_eq_right hmono,
        Polynomial.eval₂_one, pottsPointMatrix, ite_eq_right hneq]
  unfold planarPottsQPointValue planarPottsQPolynomial
  rw [Polynomial.eval₂_finsetSum]
  have hsum := Permutation.sum_invariant_eq_sum_orbits
    (β := Fin q) rotation
    (fun colour : Fin input.val.dartCount → Fin q =>
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v (colour dart)
          (colour (input.val.pairing dart)))
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      (if ∀ dart, colour (input.val.rotation dart) = colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsQEdgePolynomial q input.val colour dart
      else 0 : Polynomial ℤ).eval₂ (Int.castRingHom K) v) =
      ∑ colour : Fin input.val.dartCount → Fin q,
        if ∀ dart, colour (rotation dart) = colour dart then
          ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
            pottsPointMatrix v (colour dart)
              (colour (input.val.pairing dart))
        else 0 := by
          apply Finset.sum_congr rfl
          intro colour _
          by_cases hrotation :
              ∀ dart, colour (input.val.rotation dart) = colour dart
          · rw [ite_eq_left hrotation]
            have hrot : ∀ dart,
                colour (rotation dart) = colour dart := hrotation
            rw [ite_eq_left hrot, Polynomial.eval₂_finsetProd]
            apply Finset.prod_congr rfl
            intro dart _
            exact hfactor colour dart
          · rw [ite_eq_right hrotation]
            have hrot : ¬ ∀ dart,
                colour (rotation dart) = colour dart := hrotation
            simp [hrot]
    _ = _ := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro colour _
      by_cases h : ∀ point,
          colour (rotation point) = colour point
      · simp [h]
      · simp [h]

/-- The finite vertex set of the public rotation map. -/
abbrev PlanarPottsVertex (input : PlanarPottsInput) :=
  Permutation.OrbitQuotient
    (input.val.rotationPermutation input.property.1)

end SymPlGH.Problem
