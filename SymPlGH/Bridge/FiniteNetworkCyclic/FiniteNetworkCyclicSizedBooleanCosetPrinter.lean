module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanFreeRows
public import SymPlGH.Algorithm.Pfaffian.BooleanParityBasisFreeBackSubstituteMachine
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Source-paid Boolean affine coset printer

A checked triangular basis supplies an offset by setting every free
column to zero. Each one-hot free-parameter row supplies a generator:
back substitution of that row XOR the offset. The physical basis
frames pay for the count and the lengths of all printed vectors.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev B_finiteNetworkCyclicSizedBooleanCosetPrinter := boolBitEncoding
abbrev LB_finiteNetworkCyclicSizedBooleanCosetPrinter := listBitEncoding B_finiteNetworkCyclicSizedBooleanCosetPrinter
abbrev R_finiteNetworkCyclicSizedBooleanCosetPrinter := prodBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter B_finiteNetworkCyclicSizedBooleanCosetPrinter
abbrev FiniteNetworkCyclicSizedBooleanCosetPrinter.Basis := listBitEncoding (optionBitEncoding R_finiteNetworkCyclicSizedBooleanCosetPrinter)
open FiniteNetworkCyclicSizedBooleanCosetPrinter
abbrev N_finiteNetworkCyclicSizedBooleanCosetPrinter := natBitEncoding
abbrev FiniteNetworkCyclicSizedBooleanCosetPrinter.LN := listBitEncoding N_finiteNetworkCyclicSizedBooleanCosetPrinter

/-- Boolean offset and generators before numeric residue printing. -/
abbrev BooleanCosetWord := List Bool × List (List Bool)

noncomputable def boolBasisOffsetProgram :
    Program BoolParityBasis (List Bool) Basis LB_finiteNetworkCyclicSizedBooleanCosetPrinter := by
  let zeros := boolZeroFreeRowProgram.comp
    boolBasisFreeCountProgram
  exact boolBasisBackSubstituteFreeProgram.comp
    ((Program.identity Basis).fanout zeros)

/-- The offset program back-substitutes the all-`false` free values into the parity basis. -/
@[simp] theorem boolBasisOffsetProgram_run
    (basis : BoolParityBasis) :
    boolBasisOffsetProgram.run basis =
      boolBasisBackSubstituteFree basis
        (List.replicate (boolBasisFreeCount basis) false) := by
  simp only [boolBasisOffsetProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    boolZeroFreeRowProgram_run,
    boolBasisFreeCountProgram_run]
  exact boolBasisBackSubstituteFreeProgram_correct
    basis _ (by simp)

noncomputable def boolBasisOneHotPointsProgram :
    Program BoolParityBasis (List (List Bool))
      Basis (listBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter) :=
  (retainedWordRow boolBasisBackSubstituteFreeProgram).comp
    ((Program.identity Basis).fanout
      boolBasisOneHotFreeRowsProgram)

/-- The one-hot points program back-substitutes, for each free variable, the one-hot free values at
    that variable into the parity basis. -/
@[simp] theorem boolBasisOneHotPointsProgram_run
    (basis : BoolParityBasis) :
    boolBasisOneHotPointsProgram.run basis =
      ((List.range (boolBasisFreeCount basis)).map
        (boolOneHotFreeRow (boolBasisFreeCount basis))).map
          (boolBasisBackSubstituteFree basis) := by
  simp only [boolBasisOneHotPointsProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    boolBasisOneHotFreeRowsProgram_run]
  apply List.map_congr_left
  intro row hrow
  exact boolBasisBackSubstituteFreeProgram_correct
    basis row
    (boolBasisOneHotFreeRowsProgram_lengths
      basis row (by simpa only
        [boolBasisOneHotFreeRowsProgram_run] using hrow))

/-- Exact Boolean offset/generator data derived from one pivot
table. -/
def booleanCosetOfBasis (basis : BoolParityBasis) :
    BooleanCosetWord :=
  let offset := boolBasisBackSubstituteFree basis
    (List.replicate (boolBasisFreeCount basis) false)
  let generators :=
    (List.range (boolBasisFreeCount basis)).map fun index =>
      boolRowXorPadded offset
        (boolBasisBackSubstituteFree basis
          (boolOneHotFreeRow (boolBasisFreeCount basis) index))
  (offset, generators)

/-- Standard-TM2 offset/generator printer, polynomial in the
physically framed pivot table. -/
noncomputable def booleanCosetOfBasisProgram :
    Program BoolParityBasis BooleanCosetWord
      Basis (prodBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter (listBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter)) := by
  let offset := boolBasisOffsetProgram
  let points := boolBasisOneHotPointsProgram
  let generators :=
    (retainedWordRow boolRowXorPaddedProgram).comp
      (offset.fanout points)
  exact offset.fanout generators

/-- The coset printer computes the Boolean coset of a parity basis. -/
@[simp] theorem booleanCosetOfBasisProgram_run
    (basis : BoolParityBasis) :
    booleanCosetOfBasisProgram.run basis =
      booleanCosetOfBasis basis := by
  simp [booleanCosetOfBasisProgram,
    booleanCosetOfBasis]

noncomputable def boolToNumericResidueProgram :
    Program Bool ℕ B_finiteNetworkCyclicSizedBooleanCosetPrinter N_finiteNetworkCyclicSizedBooleanCosetPrinter :=
  ofFiniteDomain B_finiteNetworkCyclicSizedBooleanCosetPrinter N_finiteNetworkCyclicSizedBooleanCosetPrinter Bool.toNat

noncomputable def boolVectorToNumericProgram :
    Program (List Bool) (List ℕ) LB_finiteNetworkCyclicSizedBooleanCosetPrinter LN :=
  mapFramedList boolToNumericResidueProgram

noncomputable def boolVectorsToNumericProgram :
    Program (List (List Bool)) (List (List ℕ))
      (listBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter) (listBitEncoding LN) :=
  mapFramedList boolVectorToNumericProgram

/-- Numeric `ZMod 2` coset word with the basis width retained. -/
def numericCosetOfBasis (basis : BoolParityBasis) :
    CosetWord :=
  (basis.length,
    ((booleanCosetOfBasis basis).1.map Bool.toNat,
      (booleanCosetOfBasis basis).2.map
        (List.map Bool.toNat)))

/-- The complete costed numeric coset printer from one physical
pivot table. -/
noncomputable def numericCosetOfBasisProgram :
    Program BoolParityBasis CosetWord Basis cosetEncoding := by
  let width := (unaryToBinary.comp
    (framedListLengthUnary (optionBitEncoding R_finiteNetworkCyclicSizedBooleanCosetPrinter)))
  let boolean := booleanCosetOfBasisProgram
  let offset := boolVectorToNumericProgram.comp
    ((projectFirst LB_finiteNetworkCyclicSizedBooleanCosetPrinter (listBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter)).comp boolean)
  let generators := boolVectorsToNumericProgram.comp
    ((projectSecond LB_finiteNetworkCyclicSizedBooleanCosetPrinter (listBitEncoding LB_finiteNetworkCyclicSizedBooleanCosetPrinter)).comp boolean)
  exact width.fanout (offset.fanout generators)

/-- The coset program computes the coset of a parity basis. -/
@[simp] theorem numericCosetOfBasisProgram_run
    (basis : BoolParityBasis) :
    numericCosetOfBasisProgram.run basis =
      numericCosetOfBasis basis := by
  simp [numericCosetOfBasisProgram,
    numericCosetOfBasis,
    boolVectorToNumericProgram,
    boolVectorsToNumericProgram,
    boolToNumericResidueProgram]

/-- The offset of the Boolean coset of a basis has the basis width. -/
theorem booleanCosetOfBasis_offset_length
    (basis : BoolParityBasis) :
    (booleanCosetOfBasis basis).1.length = basis.length := by
  simp [booleanCosetOfBasis,
    boolBasisBackSubstituteFree_length]

/-- The Boolean coset printed from a parity basis has one generator per free column. -/
theorem booleanCosetOfBasis_generators_length
    (basis : BoolParityBasis) :
    (booleanCosetOfBasis basis).2.length =
      boolBasisFreeCount basis := by
  simp [booleanCosetOfBasis]

/-- Each generator of the Boolean coset of a basis has the basis width. -/
theorem booleanCosetOfBasis_generator_width
    (basis : BoolParityBasis) (generator : List Bool)
    (hgenerator : generator ∈
      (booleanCosetOfBasis basis).2) :
    generator.length = basis.length := by
  simp only [booleanCosetOfBasis] at hgenerator
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hgenerator
  simp [boolRowXorPadded,
    boolBasisBackSubstituteFree_length]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
