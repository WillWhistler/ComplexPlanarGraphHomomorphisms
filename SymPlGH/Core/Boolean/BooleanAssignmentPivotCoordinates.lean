module

public import SymPlGH.Core.Boolean.BooleanAssignmentShear
public import SymPlGH.Core.Boolean.BooleanAssignmentSumSplit
public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.Abel

/-!
# Exact assignment coordinates for pivot basis shears

The correction bit for each selected pivot is the binary dot product
of the surviving assignment with supplied polar coefficients. The
XOR shears and physical index-removal equivalences then give genuine
bijections of assignments, with checked vector-decomposition
identities. No matrix representation or machine cost is assumed.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators

/-- The Boolean bit represented by a field-two coefficient. -/
def boolOfF2 (value : ZMod 2) : Bool := value = 1

/-- Converting a `ZMod 2` value to a Boolean and back gives the value. -/
@[simp] theorem boolToF2_boolOfF2 (value : ZMod 2) :
    boolToF2 (boolOfF2 value) = value := by
  fin_cases value
  · have h : (0 : ZMod 2) ≠ 1 := zero_ne_one
    change (if decide ((0 : ZMod 2) = 1) = true
      then (1 : ZMod 2) else 0) = 0
    rw [decide_eq_false h]
    rfl
  · change (if decide ((1 : ZMod 2) = 1) = true
      then (1 : ZMod 2) else 0) = 1
    rw [decide_eq_true rfl]
    rfl

/-- The parity `Σ_j bits j · coefficient j` as a boolean. -/
def booleanOnePivotCorrection {m : ℕ}
    (coefficient : Fin m → ZMod 2)
    (bits : Fin m → Bool) : Bool :=
  boolOfF2
    (∑ j, boolToF2 (bits j) * coefficient j)

/-- An assignment equivalence for an arbitrary one-pivot basis
shear, with coefficients indexed by the physical survivors. -/
def booleanOnePivotCoordinates {n : ℕ}
    (pivot : Fin n)
    (coefficient : Fin (n - 1) → ZMod 2) :
    (Bool × (Fin (n - 1) → Bool)) ≃
      (Fin n → Bool) :=
  booleanAssignmentShearedRemoveOne pivot
    (booleanOnePivotCorrection coefficient)

private theorem one_pivot_shear_sum
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (a : ZMod 2)
    (b k : Fin m → ZMod 2)
    (u : V) (x : Fin m → V) :
    (a + ∑ j, b j * k j) • u +
        ∑ j, b j • x j =
      a • u +
        ∑ j, b j • (x j + k j • u) := by
  simp only [smul_add, smul_smul,
    Finset.sum_add_distrib, Finset.sum_smul,
    add_smul]
  abel

/-- The one-pivot assignment bijection exactly implements its
supplied residual-vector shear. -/
theorem booleanOnePivotCoordinates_vector
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (basis : Fin n → V)
    (pivot : Fin n)
    (coefficient : Fin (n - 1) → ZMod 2)
    (a : Bool) (bits : Fin (n - 1) → Bool) :
    (∑ i, boolToF2
      (booleanOnePivotCoordinates pivot
        coefficient (a, bits) i) • basis i) =
      boolToF2 a • basis pivot +
        ∑ j, boolToF2 (bits j) •
          (basis
              (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
                pivot).symm j).val) +
            coefficient j • basis pivot) := by
  rw [sum_removeOne pivot]
  simp only [booleanOnePivotCoordinates,
    booleanAssignmentShearedRemoveOne_pivot,
    booleanAssignmentShearedRemoveOne_survivor,
    boolToF2_xor,
    booleanOnePivotCorrection,
    boolToF2_boolOfF2]
  exact one_pivot_shear_sum
    (boolToF2 a)
      (fun j => boolToF2 (bits j))
      coefficient (basis pivot)
      (fun j => basis
        (((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
          pivot).symm j).val))

/-- Boolean assignments of `Fin n` in the coordinates of a two-pivot basis shear: the two pivot
    bits and the remaining bits. -/
def booleanTwoPivotCoordinates {n : ℕ}
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCoefficient secondCoefficient :
      Fin (n - 2) → ZMod 2) :
    (Bool × Bool × (Fin (n - 2) → Bool)) ≃
      (Fin n → Bool) :=
  booleanAssignmentShearedRemoveTwo first second
    hdistinct
      (booleanOnePivotCorrection firstCoefficient)
      (booleanOnePivotCorrection secondCoefficient)

private theorem two_pivot_shear_sum
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {m : ℕ} (a c : ZMod 2)
    (b k l : Fin m → ZMod 2)
    (u v : V) (x : Fin m → V) :
    (a + ∑ j, b j * k j) • u +
      (c + ∑ j, b j * l j) • v +
        ∑ j, b j • x j =
      a • u + c • v +
        ∑ j, b j •
          (x j + k j • u + l j • v) := by
  simp only [smul_add, smul_smul,
    Finset.sum_add_distrib, Finset.sum_smul,
    add_smul]
  abel

/-- The two-pivot assignment bijection exactly implements its
supplied pair of residual-vector shears. -/
theorem booleanTwoPivotCoordinates_vector
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {n : ℕ}
    (basis : Fin n → V)
    (first second : Fin n)
    (hdistinct : first ≠ second)
    (firstCoefficient secondCoefficient :
      Fin (n - 2) → ZMod 2)
    (a b : Bool) (bits : Fin (n - 2) → Bool) :
    (∑ i, boolToF2
      (booleanTwoPivotCoordinates first second
        hdistinct firstCoefficient secondCoefficient
          (a, b, bits) i) • basis i) =
      boolToF2 a • basis first +
        boolToF2 b • basis second +
          ∑ j, boolToF2 (bits j) •
            (basis
                (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
                  first second hdistinct).symm j).val) +
              firstCoefficient j • basis first +
                secondCoefficient j • basis second) := by
  rw [sum_removeTwo first second hdistinct]
  simp only [booleanTwoPivotCoordinates,
    booleanAssignmentShearedRemoveTwo_first,
    booleanAssignmentShearedRemoveTwo_second,
    booleanAssignmentShearedRemoveTwo_survivor,
    boolToF2_xor,
    booleanOnePivotCorrection,
    boolToF2_boolOfF2]
  exact two_pivot_shear_sum
    (boolToF2 a) (boolToF2 b)
      (fun j => boolToF2 (bits j))
      firstCoefficient secondCoefficient
      (basis first) (basis second)
      (fun j => basis
        (((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
          first second hdistinct).symm j).val))

end SymPlGH.Core
