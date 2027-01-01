module

public import SymPlGH.Bridge.FiniteNetwork.FiniteNetworkBooleanAffineCoordinate
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicBooleanAffineBackSubstitute

/-!
# Boolean lists as finite `ZMod 2` coordinate vectors

This bridge identifies the free-bit lists used by the costed printer
with finite field coordinate vectors. Addition is componentwise XOR;
the standard coordinate vectors are the printed one-hot rows.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Problem.Matching
open SymPlGH.Algorithm.Pfaffian

/-- Canonical Boolean bit of a two-element field value. -/
def boolOfZModTwo (value : ZMod 2) : Bool :=
  decide (value = 1)

/-- Converting a `ZMod 2` value to a Boolean and back recovers it. -/
theorem boolParityValue_boolOfZModTwo
    (value : ZMod 2) :
    boolParityValue (boolOfZModTwo value) = value := by
  have hcast := ZMod.natCast_zmod_val value
  have hlt : value.val < 2 := value.val_lt
  have hvalue : value.val = 0 ∨ value.val = 1 := by omega
  rcases hvalue with hzero | hone
  · have hz : value = 0 := by
      simpa [hzero] using hcast.symm
    subst value
    decide
  · have ho : value = 1 := by
      simpa [hone] using hcast.symm
    subst value
    decide

/-- Converting a Boolean to `ZMod 2` and back recovers it. -/
theorem boolOfZModTwo_boolParityValue
    (bit : Bool) :
    boolOfZModTwo (boolParityValue bit) = bit := by
  cases bit <;> decide

/-- The Boolean of a sum in `ZMod 2` is the exclusive or of the Booleans. -/
theorem boolOfZModTwo_add
    (first second : ZMod 2) :
    boolOfZModTwo (first + second) =
      (boolOfZModTwo first ^^ boolOfZModTwo second) := by
  apply boolParityValue_injective
  simp [boolParityValue_xor,
    boolParityValue_boolOfZModTwo]

/-- Print a finite field coordinate vector as a full-width Boolean
list. -/
def boolListOfZModVector (count : ℕ)
    (vector : Fin count → ZMod 2) : List Bool :=
  List.ofFn (fun coordinate : Fin count =>
    boolOfZModTwo (vector coordinate))

/-- The Boolean list of a `ZMod 2` vector has the vector's length. -/
theorem boolListOfZModVector_length
    (count : ℕ) (vector : Fin count → ZMod 2) :
    (boolListOfZModVector count vector).length = count := by
  simp [boolListOfZModVector]

/-- The Boolean list of the zero vector is all `false`. -/
theorem boolListOfZModVector_zero (count : ℕ) :
    boolListOfZModVector count 0 =
      List.replicate count false := by
  apply List.ext_getElem
  · simp [boolListOfZModVector]
  · intro index hleft hright
    simp [boolListOfZModVector,
      boolOfZModTwo]

/-- The Boolean list of the basis vector at `index` is the one-hot row at `index`. -/
theorem boolListOfZModVector_single
    (count : ℕ) (index : Fin count) :
    boolListOfZModVector count
      (Pi.single index (1 : ZMod 2)) =
        boolOneHotFreeRow count index.val := by
  apply List.ext_getElem
  · simp [boolListOfZModVector,
      boolOneHotFreeRow]
  · intro coordinate hleft hright
    have hcoord : coordinate < count := by
      simpa [boolListOfZModVector] using hleft
    let j : Fin count := ⟨coordinate, hcoord⟩
    by_cases h : j = index
    · have hval : index.val = coordinate := by
        simpa [j] using congrArg Fin.val h.symm
      simp [boolListOfZModVector,
        boolOneHotFreeRow, j, h, hval,
        boolOfZModTwo]
    · have hval : index.val ≠ coordinate := by
        intro heq
        apply h
        exact Fin.ext heq.symm
      simp [boolListOfZModVector,
        boolOneHotFreeRow, j, h, hval,
        boolOfZModTwo]

/-- The Boolean list of a sum is the pointwise exclusive or. -/
theorem boolListOfZModVector_add
    (count : ℕ)
    (first second : Fin count → ZMod 2) :
    boolListOfZModVector count (first + second) =
      boolRowXor
        (boolListOfZModVector count first)
        (boolListOfZModVector count second) := by
  apply List.ext_getElem
  · simp [boolListOfZModVector,
      boolRowXor_length]
  · intro index hleft hright
    have hi : index < count := by
      simpa [boolListOfZModVector] using hleft
    simp only [boolListOfZModVector, boolRowXor,
      List.getElem_zipWith, List.getElem_ofFn,
      Pi.add_apply]
    exact boolOfZModTwo_add _ _

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
