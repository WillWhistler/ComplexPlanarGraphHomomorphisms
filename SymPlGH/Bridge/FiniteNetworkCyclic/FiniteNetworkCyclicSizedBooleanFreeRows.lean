module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedBooleanRowsSemantics
public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeEquiv
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid free-column parameter rows

The full pivot table physically pays for every free column. Filtering
its empty slots gives a unary free-column count; that count pays for
the zero parameter row and every one-hot parameter row.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev B_finiteNetworkCyclicSizedBooleanFreeRows := boolBitEncoding
abbrev LB_finiteNetworkCyclicSizedBooleanFreeRows := listBitEncoding B_finiteNetworkCyclicSizedBooleanFreeRows
abbrev FiniteNetworkCyclicSizedBooleanFreeRows.Row := prodBitEncoding LB_finiteNetworkCyclicSizedBooleanFreeRows B_finiteNetworkCyclicSizedBooleanFreeRows
open FiniteNetworkCyclicSizedBooleanFreeRows
abbrev FiniteNetworkCyclicSizedBooleanFreeRows.Basis := listBitEncoding (optionBitEncoding Row)
abbrev N_finiteNetworkCyclicSizedBooleanFreeRows := natBitEncoding
abbrev FiniteNetworkCyclicSizedBooleanFreeRows.U := unaryNatBitEncoding

noncomputable def basisSlotIsFreeProgram :
    Program (Option BoolParityRow) Bool
      (optionBitEncoding Row) B_finiteNetworkCyclicSizedBooleanFreeRows :=
  (ofFiniteDomain B_finiteNetworkCyclicSizedBooleanFreeRows B_finiteNetworkCyclicSizedBooleanFreeRows (!·)).comp
    (optionIsSomeProgram Row)

@[simp] theorem basisSlotIsFreeProgram_run
    (entry : Option BoolParityRow) :
    basisSlotIsFreeProgram.run entry = entry.isNone := by
  cases entry <;> rfl

/-- The unary-encoded number of free columns in a physical pivot
table. -/
noncomputable def boolBasisFreeCountProgram :
    Program BoolParityBasis ℕ Basis U :=
  (framedListLengthUnary (optionBitEncoding Row)).comp
    (filterFramedList basisSlotIsFreeProgram)

/-- The free count program computes the number of free columns of a basis. -/
@[simp] theorem boolBasisFreeCountProgram_run
    (basis : BoolParityBasis) :
    boolBasisFreeCountProgram.run basis =
      boolBasisFreeCount basis := by
  simp only [boolBasisFreeCountProgram, Program.comp_run,
    framedListLengthUnary_run, filterFramedList_run]
  induction basis with
  | nil => rfl
  | cons entry rest ih =>
      cases entry <;>
        simp [basisSlotIsFreeProgram_run,
          boolBasisFreeCount, ih]

/-- A fixed-length zero free-parameter vector. -/
noncomputable def boolZeroFreeRowProgram :
    Program ℕ (List Bool) U LB_finiteNetworkCyclicSizedBooleanFreeRows :=
  (mapFramedList (constant unitBitEncoding B_finiteNetworkCyclicSizedBooleanFreeRows false)).comp
    unaryMarkers

/-- The zero free row program writes the all-`false` row. -/
@[simp] theorem boolZeroFreeRowProgram_run (count : ℕ) :
    boolZeroFreeRowProgram.run count =
      List.replicate count false := by
  simp [boolZeroFreeRowProgram, unaryMarkers]

/-- A one-hot free-parameter vector, indexed from zero. Out-of-range
indices yield the all-zero row. -/
def boolOneHotFreeRow (count index : ℕ) : List Bool :=
  (List.range count).map (fun coordinate =>
    decide (index = coordinate))

/-- Standard-TM2 printer for a one-hot free-parameter vector. -/
noncomputable def boolOneHotFreeRowProgram :
    Program (ℕ × ℕ) (List Bool)
      (prodBitEncoding U N_finiteNetworkCyclicSizedBooleanFreeRows) LB_finiteNetworkCyclicSizedBooleanFreeRows := by
  let count : Program _ ℕ (prodBitEncoding U N_finiteNetworkCyclicSizedBooleanFreeRows) U :=
    projectFirst U N_finiteNetworkCyclicSizedBooleanFreeRows
  let index : Program _ ℕ (prodBitEncoding U N_finiteNetworkCyclicSizedBooleanFreeRows) N_finiteNetworkCyclicSizedBooleanFreeRows :=
    projectSecond U N_finiteNetworkCyclicSizedBooleanFreeRows
  let coordinates := unaryRange.comp count
  exact (retainedWordRow equal).comp
    (index.fanout coordinates)

/-- The one-hot program computes the one-hot row. -/
@[simp] theorem boolOneHotFreeRowProgram_run
    (count index : ℕ) :
    boolOneHotFreeRowProgram.run (count, index) =
      boolOneHotFreeRow count index := by
  simp [boolOneHotFreeRowProgram,
    boolOneHotFreeRow]

/-- Print all free-column one-hot parameter vectors. The free count
is recovered from the physical pivot table, not from a binary field. -/
noncomputable def boolBasisOneHotFreeRowsProgram :
    Program BoolParityBasis (List (List Bool))
      Basis (listBitEncoding LB_finiteNetworkCyclicSizedBooleanFreeRows) := by
  let count := boolBasisFreeCountProgram
  let indices := unaryRange.comp count
  exact (retainedWordRow boolOneHotFreeRowProgram).comp
    (count.fanout indices)

/-- The one-hot free rows program writes one row per free column. -/
@[simp] theorem boolBasisOneHotFreeRowsProgram_run
    (basis : BoolParityBasis) :
    boolBasisOneHotFreeRowsProgram.run basis =
      (List.range (boolBasisFreeCount basis)).map
        (boolOneHotFreeRow (boolBasisFreeCount basis)) := by
  simp [boolBasisOneHotFreeRowsProgram]

/-- The one-hot row has the given length. -/
theorem boolOneHotFreeRow_length (count index : ℕ) :
    (boolOneHotFreeRow count index).length = count := by
  simp [boolOneHotFreeRow]

/-- Every one-hot free row has the free count as length. -/
theorem boolBasisOneHotFreeRowsProgram_lengths
    (basis : BoolParityBasis)
    (row : List Bool)
    (hrow : row ∈ boolBasisOneHotFreeRowsProgram.run basis) :
    row.length = boolBasisFreeCount basis := by
  rw [boolBasisOneHotFreeRowsProgram_run] at hrow
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp hrow
  exact boolOneHotFreeRow_length _ _

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
