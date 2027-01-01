module

public import SymPlGH.Bridge.PlaneNumericFaceEndpointSemantics
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# Costed inversion parity of numbered odd letters

Each entry carries its destination rank and its oddness bit. The list
order is the source order. The parity machine enumerates all ordered
pairs of source positions and tests the literal Koszul inversion
condition. Its two nested list loops are paid for by the physical
frames of the input list.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_planeNumericPhaseMachine := natBitEncoding
abbrev B_planeNumericPhaseMachine := boolBitEncoding
abbrev PlaneNumericPhaseMachine.NB := prodBitEncoding N_planeNumericPhaseMachine B_planeNumericPhaseMachine
open PlaneNumericPhaseMachine
abbrev INB := prodBitEncoding N_planeNumericPhaseMachine NB
abbrev IINB := prodBitEncoding INB INB
abbrev PlaneNumericPhaseMachine.LNB := listBitEncoding NB
abbrev LINB := listBitEncoding INB

/-- One source-position pair contributes to the odd inversion parity
exactly when both letters are odd and their destination order flips. -/
def numericOddInversionBit
    (first second : ℕ × (ℕ × Bool)) : Bool :=
  decide (first.1 < second.1) &&
    first.2.2 && second.2.2 &&
      decide (second.2.1 < first.2.1)

/-- A fixed Boolean circuit for one numeric inversion test. -/
noncomputable def numericOddInversionBitProgram :
    Program ((ℕ × (ℕ × Bool)) ×
      (ℕ × (ℕ × Bool))) Bool IINB B_planeNumericPhaseMachine := by
  let firstProgram : Program _ _ IINB INB :=
    projectFirst INB INB
  let secondProgram : Program _ _ IINB INB :=
    projectSecond INB INB
  let firstPos : Program _ _ IINB N_planeNumericPhaseMachine :=
    (projectFirst N_planeNumericPhaseMachine NB).comp firstProgram
  let secondPos : Program _ _ IINB N_planeNumericPhaseMachine :=
    (projectFirst N_planeNumericPhaseMachine NB).comp secondProgram
  let firstEntry : Program _ _ IINB NB :=
    (projectSecond N_planeNumericPhaseMachine NB).comp firstProgram
  let secondEntry : Program _ _ IINB NB :=
    (projectSecond N_planeNumericPhaseMachine NB).comp secondProgram
  let first_rank : Program _ _ IINB N_planeNumericPhaseMachine :=
    (projectFirst N_planeNumericPhaseMachine B_planeNumericPhaseMachine).comp firstEntry
  let secondRank : Program _ _ IINB N_planeNumericPhaseMachine :=
    (projectFirst N_planeNumericPhaseMachine B_planeNumericPhaseMachine).comp secondEntry
  let firstBit : Program _ _ IINB B_planeNumericPhaseMachine :=
    (projectSecond N_planeNumericPhaseMachine B_planeNumericPhaseMachine).comp firstEntry
  let secondBit : Program _ _ IINB B_planeNumericPhaseMachine :=
    (projectSecond N_planeNumericPhaseMachine B_planeNumericPhaseMachine).comp secondEntry
  let sourceOrder : Program _ _ IINB B_planeNumericPhaseMachine :=
    lessThan.comp (firstPos.fanout secondPos)
  let destinationFlip : Program _ _ IINB B_planeNumericPhaseMachine :=
    lessThan.comp (secondRank.fanout first_rank)
  let boolAnd : Program (Bool × Bool) Bool
      (prodBitEncoding B_planeNumericPhaseMachine B_planeNumericPhaseMachine) B_planeNumericPhaseMachine :=
    ofFiniteDomain (prodBitEncoding B_planeNumericPhaseMachine B_planeNumericPhaseMachine) B_planeNumericPhaseMachine
      (fun pair => pair.1 && pair.2)
  exact (boolAnd.comp
    ((boolAnd.comp (sourceOrder.fanout firstBit)).fanout
      (boolAnd.comp (secondBit.fanout destinationFlip)))).transport
        (fun pair => numericOddInversionBit pair.1 pair.2)
        (by
          rintro ⟨first, second⟩
          simp [numericOddInversionBit, sourceOrder,
            destinationFlip, firstPos, secondPos,
            first_rank, secondRank, firstBit,
            secondBit, firstEntry, secondEntry,
            firstProgram, secondProgram,
            boolAnd, projectFirst_run,
            projectSecond_run, Bool.and_assoc])

/-- `numericOddInversionBitProgram` computes `numericOddInversionBit`. -/
@[simp] theorem numericOddInversionBitProgram_run
    (first second : ℕ × (ℕ × Bool)) :
    numericOddInversionBitProgram.run
      (first, second) =
      numericOddInversionBit first second := rfl

/-- The finite pairwise inversion parity of source-ordered numeric
letters. -/
def numericOddInversionPhase
    (letters : List (ℕ × Bool)) : Bool :=
  let indexed := letters.mapIdx fun pos letter => (pos, letter)
  (indexed.flatMap fun first =>
    indexed.map fun second =>
      numericOddInversionBit first second).foldl
        Bool.xor false

/-- Standard polynomial-time TM2 computing the exact Boolean parity of
the pairwise inversion count. -/
noncomputable def numericOddInversionPhaseProgram :
    Program (List (ℕ × Bool)) Bool LNB B_planeNumericPhaseMachine := by
  let indexed : Program _ _ LNB LINB :=
    enumerateFramedList NB
  let pairs : Program _ _ LNB
      (listBitEncoding IINB) :=
    (cartesianFramedList INB INB).comp
      (indexed.fanout indexed)
  let inversionBits : Program _ _ LNB
      (listBitEncoding B_planeNumericPhaseMachine) :=
    (mapFramedList numericOddInversionBitProgram).comp pairs
  exact xorFramedListProgram.comp inversionBits

/-- The odd inversion phase program computes the inversion parity of the letters. -/
@[simp] theorem numericOddInversionPhaseProgram_run
    (letters : List (ℕ × Bool)) :
    numericOddInversionPhaseProgram.run letters =
      numericOddInversionPhase letters := by
  simp [numericOddInversionPhaseProgram,
    numericOddInversionPhase,
    cartesianFramedList_run, List.flatMap_def,
    List.map_map, Function.comp_def,
    numericOddInversionBitProgram_run]

end SymPlGH.Bridge
