module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPAffineSupportLinearCoordinates
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanCosetPrinter

/-!
# Affine columns and the printed Boolean coset

The source-paid coset printer represents each homogeneous column as
the XOR of a one-hot free-column solution with the zero-column
solution. These are the same columns used by the field-two affine
coordinate map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open FiniteNetworkCyclicSmith

private theorem boolRowXorPadded_getD
    (first second : List Bool) (index : ℕ)
    (hindex : index < first.length) :
    (boolRowXorPadded first second)[index]?.getD false =
      (first[index]?.getD false ^^ second[index]?.getD false) := by
  have hpadded : index < (boolRowXorPadded first second).length := by
    simpa [boolRowXorPadded] using hindex
  rw [List.getElem?_eq_getElem hpadded,
    List.getElem?_eq_getElem hindex]
  simp [boolRowXorPadded, List.getElem_mapIdx]

/-- The field-two linear map uses exactly the generator printed in
the Boolean coset word. -/
theorem boolBasisFieldLinear_single_eq_printedGenerator
    (basis : BoolParityBasis)
    (coordinate : Fin (boolBasisFreeCount basis))
    (index : Fin basis.length) :
    boolBasisFieldLinear basis
        (Pi.single coordinate (1 : ZMod 2)) index =
      boolParityValue
        ((((booleanCosetOfBasis basis).2[coordinate.val]?).getD
          [])[index.val]?.getD false) := by
  rw [boolBasisFieldLinear_single,
    boolBasisFieldOffset_apply]
  have hrow :
      ((booleanCosetOfBasis basis).2[coordinate.val]?).getD [] =
        boolRowXorPadded
          (boolBasisBackSubstituteFree basis
            (List.replicate (boolBasisFreeCount basis) false))
          (boolBasisBackSubstituteFree basis
            (boolOneHotFreeRow (boolBasisFreeCount basis)
              coordinate.val)) := by
    simp [booleanCosetOfBasis]
  rw [hrow, boolRowXorPadded_getD]
  · simp [boolBasisFieldCoordinate,
      boolListOfZModVector_single,
      boolParityValue_xor, add_comm]
  · simp [boolBasisBackSubstituteFree_length]

end SymPlGH.Bridge
