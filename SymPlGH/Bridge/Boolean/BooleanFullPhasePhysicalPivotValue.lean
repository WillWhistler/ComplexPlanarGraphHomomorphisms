module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseCoordinateValue
public import SymPlGH.Core.Boolean.BooleanFullPhasePivotAssignment

/-!
# Exact Boolean phase sum through one physical pivot basis change

The assignment equivalences are constructed explicitly from the
surviving physical indices and XOR shears. The only algebraic
hypotheses are the indicated polar pivot entries and the supplied
phase tags. These formulas do not claim that the costed matrix
machine's accumulator follows the same recurrence.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- Exact one-variable recurrence on the source Boolean coordinate
sum, with the checked physical one-index survivor order. -/
theorem BooleanModFourQuadratic.diagonal_physical_pivot_value
    {n : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (phases : Fin n → Fin 4)
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (pivot : Fin n)
    (hpivot : C (basis pivot) (basis pivot) = 1) :
    (∑ bits : Fin n → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      (1 + fourthPhase ι ((phases pivot).val : ZMod 4)) *
        (∑ bits : Fin (n - 1) → Bool,
          fourthPhase ι
            (Q (∑ j, boolToF2 (bits j) •
              diagonalPivotRemainder C
                (basis pivot)
                (basis
                  (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
                    pivot).symm j).val))))) := by
  refine BooleanModFourQuadratic.diagonal_coordinate_value
    Q ι hι basis
    (basis pivot)
    (fun j => diagonalPivotRemainder C
      (basis pivot)
        (basis
          (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
            pivot).symm j).val)))
    (phases pivot) (hPhases pivot) ?_
      (booleanDiagonalPivotCoordinates C basis pivot) ?_
  · intro j
    exact diagonalPivotRemainder_orthogonal_left
      C (basis pivot) _ hpivot
        (Q.polar_symmetric _ _)
  · intro a bits
    exact booleanDiagonalPivotCoordinates_vector
      C basis pivot a bits

/-- Exact two-variable recurrence on the source Boolean coordinate
sum. Only the selected pair has to have zero polar diagonal; the
ambient form may remain nonalternating after earlier pivots. -/
theorem BooleanModFourQuadratic.pair_physical_pivot_value
    {n : ℕ}
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (phases : Fin n → Fin 4)
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (hfirst : C (basis first) (basis first) = 0)
    (hsecond : C (basis second) (basis second) = 0)
    (hpivot : C (basis first) (basis second) = 1) :
    (∑ bits : Fin n → Bool,
      fourthPhase ι
        (Q (∑ i, boolToF2 (bits i) • basis i))) =
      booleanHyperbolicBlock ι
        (phases first) (phases second) *
        (∑ bits : Fin (n - 2) → Bool,
          fourthPhase ι
            (Q (∑ j, boolToF2 (bits j) •
              alternatingPairRemainder C
                (basis first) (basis second)
                (basis
                  (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
                    first second hdistinct).symm j).val))))) := by
  refine BooleanModFourQuadratic.pair_coordinate_value
    Q ι hι basis
    (basis first) (basis second)
    (fun j => alternatingPairRemainder C
      (basis first) (basis second)
        (basis
          (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm j).val)))
    hpivot (phases first) (phases second)
      (hPhases first) (hPhases second)
      ?_ ?_
      (booleanPairPivotCoordinates C basis
        first second hdistinct) ?_
  · intro j
    exact (Q.local_pair_remainder_orthogonal
      (basis first) (basis second) _
        hfirst hsecond hpivot).1
  · intro j
    exact (Q.local_pair_remainder_orthogonal
      (basis first) (basis second) _
        hfirst hsecond hpivot).2
  · intro a b bits
    exact booleanPairPivotCoordinates_vector
      C basis first second hdistinct a b bits

end SymPlGH.Bridge
