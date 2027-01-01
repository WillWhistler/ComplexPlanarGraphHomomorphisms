module

public import SymPlGH.Algorithm.Pfaffian.FiniteElimination
public import SymPlGH.Statement.Defs
public import SymPlGH.Statement.CoordinateBoundScalar
public import SymPlGH.Algorithm.Pfaffian.RationalOutputSize
public import SymPlGH.Statement.CoordinateArithmetic
public import SymPlGH.Statement.CoordinateVariableProductSize
public import SymPlGH.Statement.CoordinateInputHeightSize

/-!
# Rational sizes of a fixed-field Pfaffian's input factors

The common-denominator proof for the Pfaffian uses rational coordinates of
left-multiplication matrices. This file bounds their number and their height
using the actual matrix entries and constants from the fixed presentation.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The number of rational coordinates entering the common denominator. -/
theorem Presentation.heightValues_card_le {d : ℕ}
    (P : Presentation d) (weights : Finset P.K) :
    (P.heightValues weights).card ≤
      1 + weights.card * P.dimension ^ 2 + P.dimension := by
  classical
  let coeffs : Finset ℚ :=
    (Finset.univ : Finset
      (weights × Fin P.dimension × Fin P.dimension)).image
      (fun triple => P.mulCoeff triple.1.val triple.2.1 triple.2.2)
  let ones : Finset ℚ :=
    (Finset.univ : Finset (Fin P.dimension)).image
      (fun i => P.coordinates 1 i)
  have hzero := Finset.card_insert_le (0 : ℚ) (coeffs ∪ ones)
  have hunion := Finset.card_union_le coeffs ones
  have hcoeff := Finset.card_image_le
    (s := (Finset.univ : Finset
      (weights × Fin P.dimension × Fin P.dimension)))
    (f := fun triple => P.mulCoeff triple.1.val triple.2.1 triple.2.2)
  have hones := Finset.card_image_le
    (s := (Finset.univ : Finset (Fin P.dimension)))
    (f := fun i => P.coordinates 1 i)
  change coeffs.card ≤ _ at hcoeff
  change ones.card ≤ _ at hones
  have hcoeffCard :
      (Finset.univ : Finset
        (weights × Fin P.dimension × Fin P.dimension)).card =
      weights.card * P.dimension ^ 2 := by simp [pow_two]
  have honesCard :
      (Finset.univ : Finset (Fin P.dimension)).card =
      P.dimension := by simp
  rw [hcoeffCard] at hcoeff
  rw [honesCard] at hones
  change (insert (0 : ℚ) (coeffs ∪ ones)).card ≤ _
  omega

end SymPlGH.Problem
