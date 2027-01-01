module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisAffineBackSubstitution
public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkBooleanAffineListCoordinates

/-!
# Field-two coordinates of free-column back substitution

The finite free-coordinate vector is printed as a Boolean row and
passed through the triangular back-substitution function. Each output
coordinate is affine over `ZMod 2`. Its value at zero and at the
one-hot free rows therefore determines a linear part and an offset.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open FiniteNetworkCyclicSmith
open scoped BigOperators

private theorem boolRowXor_getD
    (first second : List Bool)
    (hlength : first.length = second.length)
    (index : ℕ) (hindex : index < first.length) :
    (boolRowXor first second)[index]?.getD false =
      (first[index]?.getD false ^^
        second[index]?.getD false) := by
  have hsecond : index < second.length := by omega
  have hpair : index < (boolRowXor first second).length := by
    simpa [boolRowXor_length, hlength] using hindex
  rw [List.getElem?_eq_getElem hpair,
    List.getElem?_eq_getElem hindex,
    List.getElem?_eq_getElem hsecond]
  simp [boolRowXor, List.getElem_zipWith]

private theorem boolVectorXor3_getD
    (first second third : List Bool)
    (hfirst : first.length = second.length)
    (hsecond : second.length = third.length)
    (index : ℕ) (hindex : index < first.length) :
    (boolVectorXor3 first second third)[index]?.getD false =
      ((first[index]?.getD false ^^
        second[index]?.getD false) ^^
          third[index]?.getD false) := by
  have hpair : (boolRowXor first second).length = third.length := by
    simp [boolRowXor_length, hfirst, hsecond]
  rw [boolVectorXor3, boolRowXor_getD _ _ hpair]
  · rw [boolRowXor_getD first second hfirst index hindex]
  · simpa [boolRowXor_length, hfirst] using hindex

/-- One field-two coordinate of the assignment chosen by a finite
free-parameter vector. -/
def boolBasisFieldCoordinate
    (basis : BoolParityBasis)
    (index : Fin basis.length)
    (free : Fin (boolBasisFreeCount basis) → ZMod 2) : ZMod 2 :=
  boolParityValue <|
    (boolBasisBackSubstituteFree basis
      (boolListOfZModVector (boolBasisFreeCount basis) free))[index.val]?.getD false

/-- Every output coordinate obeys the three-point affine identity. -/
theorem boolBasisFieldCoordinate_affine_three
    (basis : BoolParityBasis)
    (index : Fin basis.length)
    (first second third :
      Fin (boolBasisFreeCount basis) → ZMod 2) :
    boolBasisFieldCoordinate basis index
        (first + second + third) =
      boolBasisFieldCoordinate basis index first +
        boolBasisFieldCoordinate basis index second +
          boolBasisFieldCoordinate basis index third := by
  let count := boolBasisFreeCount basis
  let firstRow := boolListOfZModVector count first
  let secondRow := boolListOfZModVector count second
  let thirdRow := boolListOfZModVector count third
  have hfirst : firstRow.length = count :=
    boolListOfZModVector_length count first
  have hsecond : secondRow.length = count :=
    boolListOfZModVector_length count second
  have hthird : thirdRow.length = count :=
    boolListOfZModVector_length count third
  have hinput :
      boolListOfZModVector count (first + second + third) =
        boolVectorXor3 firstRow secondRow thirdRow := by
    simp [boolVectorXor3, firstRow, secondRow, thirdRow,
      boolListOfZModVector_add]
  let a := boolBasisBackSubstituteFree basis firstRow
  let b := boolBasisBackSubstituteFree basis secondRow
  let c := boolBasisBackSubstituteFree basis thirdRow
  have ha : a.length = basis.length := by
    simp [a, boolBasisBackSubstituteFree_length]
  have hb : b.length = basis.length := by
    simp [b, boolBasisBackSubstituteFree_length]
  have hc : c.length = basis.length := by
    simp [c, boolBasisBackSubstituteFree_length]
  have hback := boolBasisBackSubstituteFree_xor3
    basis firstRow secondRow thirdRow hfirst hsecond hthird
  rw [← hinput] at hback
  have hcoordinate := congrArg
    (fun row : List Bool =>
      boolParityValue (row[index.val]?.getD false)) hback
  rw [boolVectorXor3_getD a b c (by omega) (by omega)
    index.val (by omega)] at hcoordinate
  simp only [boolParityValue_xor] at hcoordinate
  exact hcoordinate

/-- The field-two assignment selected by zero free coordinates. -/
def boolBasisFieldOffset (basis : BoolParityBasis) :
    Fin basis.length → ZMod 2 :=
  fun index => boolBasisFieldCoordinate basis index 0

/-- The offset coordinates are exactly the Boolean solution printed
from the all-zero free row. -/
theorem boolBasisFieldOffset_apply
    (basis : BoolParityBasis) (index : Fin basis.length) :
    boolBasisFieldOffset basis index =
      boolParityValue
        ((boolBasisBackSubstituteFree basis
          (List.replicate (boolBasisFreeCount basis) false))[index.val]?.getD false) := by
  simp [boolBasisFieldOffset, boolBasisFieldCoordinate,
    boolListOfZModVector_zero]

/-- The linear part of back substitution, with one column for every
free variable. Its entries are differences between the one-hot and
zero free-coordinate solutions. -/
noncomputable def boolBasisFieldLinear (basis : BoolParityBasis) :
    (Fin (boolBasisFreeCount basis) → ZMod 2) →ₗ[ZMod 2]
      (Fin basis.length → ZMod 2) where
  toFun free index :=
    ∑ coordinate : Fin (boolBasisFreeCount basis),
      free coordinate *
        (boolBasisFieldCoordinate basis index
            (Pi.single coordinate 1) +
          boolBasisFieldOffset basis index)
  map_add' first second := by
    funext index
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' scalar free := by
    funext index
    simp only [Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rfl

/-- A linear-map column is the XOR difference between the one-hot
and zero free-coordinate solutions. -/
theorem boolBasisFieldLinear_single
    (basis : BoolParityBasis)
    (coordinate : Fin (boolBasisFreeCount basis))
    (index : Fin basis.length) :
    boolBasisFieldLinear basis
        (Pi.single coordinate (1 : ZMod 2)) index =
      boolBasisFieldCoordinate basis index
          (Pi.single coordinate 1) +
        boolBasisFieldOffset basis index := by
  simp [boolBasisFieldLinear, Pi.single_apply]

/-- Exact affine representation of every free-parameter solution in
field-two coordinates. -/
theorem boolBasisFieldCoordinate_eq_offset_add_linear
    (basis : BoolParityBasis)
    (free : Fin (boolBasisFreeCount basis) → ZMod 2) :
    (fun index : Fin basis.length =>
      boolBasisFieldCoordinate basis index free) =
        boolBasisFieldOffset basis +
          boolBasisFieldLinear basis free := by
  funext index
  change boolBasisFieldCoordinate basis index free =
    boolBasisFieldCoordinate basis index 0 +
      ∑ coordinate : Fin (boolBasisFreeCount basis),
        free coordinate *
          (boolBasisFieldCoordinate basis index
              (Pi.single coordinate 1) +
            boolBasisFieldCoordinate basis index 0)
  exact FiniteNetworkCyclicSmith.booleanAffine_coordinate
    (boolBasisFreeCount basis)
    (boolBasisFieldCoordinate basis index)
    (boolBasisFieldCoordinate_affine_three basis index)
    free

end SymPlGH.Bridge
