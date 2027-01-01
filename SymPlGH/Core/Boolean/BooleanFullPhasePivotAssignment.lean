module

public import SymPlGH.Core.Boolean.BooleanAssignmentPivotCoordinates
public import SymPlGH.Core.Boolean.BooleanModFourDiagonalPivot
public import SymPlGH.Core.Boolean.BooleanAlternatingPair

/-!
# Actual Boolean assignment coordinates for full-phase residuals

The generic XOR assignment equivalences specialize to the exact
diagonal and pair residual vectors used by the full mod-four pivot.
These equivalences hold for any supplied vector family; a basis or
nondegenerate polar form is unnecessary for the coordinate identity.
-/

@[expose] public section

namespace SymPlGH.Core

open LinearMap (BilinForm)
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Reindex and shear assignments for a selected diagonal pivot. -/
def booleanDiagonalPivotCoordinates
    {n : ℕ} (C : BilinForm (ZMod 2) V)
    (basis : Fin n → V) (pivot : Fin n) :
    (Bool × (Fin (n - 1) → Bool)) ≃
      (Fin n → Bool) :=
  booleanOnePivotCoordinates pivot
    (fun j => C
      (basis
        (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
          pivot).symm j).val))
      (basis pivot))

/-- The actual diagonal residual vectors give an exact equality of
old and pivot-plus-residual coordinate combinations. -/
theorem booleanDiagonalPivotCoordinates_vector
    {n : ℕ} (C : BilinForm (ZMod 2) V)
    (basis : Fin n → V) (pivot : Fin n)
    (a : Bool) (bits : Fin (n - 1) → Bool) :
    (∑ i, boolToF2
      (booleanDiagonalPivotCoordinates C basis pivot
        (a, bits) i) • basis i) =
      boolToF2 a • basis pivot +
        ∑ j, boolToF2 (bits j) •
          diagonalPivotRemainder C (basis pivot)
            (basis
              (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
                pivot).symm j).val)) := by
  simpa [booleanDiagonalPivotCoordinates,
    diagonalPivotRemainder] using
      (booleanOnePivotCoordinates_vector basis pivot
        (fun j => C
          (basis
            (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
              pivot).symm j).val))
          (basis pivot)) a bits)

private theorem module_neg_eq_self (z : V) : -z = z := by
  have htwo : z + z = 0 := by
    have hsum : z + z = ((1 : ZMod 2) + 1) • z := by
      simp [add_smul]
    rw [hsum]
    have hchar : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hchar, zero_smul]
  exact neg_eq_iff_add_eq_zero.mpr htwo

/-- Reindex and shear assignments for a selected pair pivot. The
two correction coefficients are the cross-pair polar values. -/
def booleanPairPivotCoordinates
    {n : ℕ} (C : BilinForm (ZMod 2) V)
    (basis : Fin n → V)
    (first second : Fin n)
    (hdistinct : first ≠ second) :
    (Bool × Bool × (Fin (n - 2) → Bool)) ≃
      (Fin n → Bool) :=
  booleanTwoPivotCoordinates first second hdistinct
    (fun j => C
      (basis
        (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm j).val))
      (basis second))
    (fun j => C
      (basis
        (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm j).val))
      (basis first))

/-- The actual pair residual vectors give an exact equality of old
and pair-plus-residual coordinate combinations. -/
theorem booleanPairPivotCoordinates_vector
    {n : ℕ} (C : BilinForm (ZMod 2) V)
    (basis : Fin n → V)
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (a b : Bool) (bits : Fin (n - 2) → Bool) :
    (∑ i, boolToF2
      (booleanPairPivotCoordinates C basis first second
        hdistinct (a, b, bits) i) • basis i) =
      boolToF2 a • basis first +
        boolToF2 b • basis second +
          ∑ j, boolToF2 (bits j) •
            alternatingPairRemainder C
              (basis first) (basis second)
                (basis
                  (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
                    first second hdistinct).symm j).val)) := by
  have hformula := booleanTwoPivotCoordinates_vector
    basis first second hdistinct
      (fun j => C
        (basis
          (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm j).val))
        (basis second))
      (fun j => C
        (basis
          (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
            first second hdistinct).symm j).val))
        (basis first))
      a b bits
  simpa [booleanPairPivotCoordinates,
    alternatingPairRemainder, alternatingPairPart,
    sub_eq_add_neg, module_neg_eq_self,
    add_assoc] using hformula

end SymPlGH.Core
