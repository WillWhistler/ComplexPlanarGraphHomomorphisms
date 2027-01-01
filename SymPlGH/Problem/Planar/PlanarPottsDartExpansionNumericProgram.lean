module

public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionNumeric
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Structured numeric programs for fixed-palette Potts rows

Each component is built from audited, composable standard TM2 programs.
The indexed host supplies a dart index for each physical rotation-table
entry; a first-occurrence scan computes the preceding dart.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev PlanarPottsDartExpansionNumericProgram.N := natBitEncoding
open PlanarPottsDartExpansionNumericProgram
abbrev PlanarPottsDartExpansionNumericProgram.NL := listBitEncoding N
abbrev PlanarPottsDartExpansionNumericProgram.Tables := prodBitEncoding NL NL
abbrev PlanarPottsDartExpansionNumericProgram.Entry := prodBitEncoding Tables (prodBitEncoding N N)
abbrev PlanarPottsDartExpansionNumericProgram.NR := numericRowBitEncoding

/-- Construct a two-port numeric list from its components. -/
noncomputable def numericPairPortsProgram :
    Program (ℕ × ℕ) (List ℕ)
      (prodBitEncoding N N) NL :=
  (appendFramedList N).comp
    ((singletonFramedList N).parallel
      (singletonFramedList N))

/-- Running `numericPairPortsProgram` on `(first, second)` returns `[first, second]`. -/
@[simp] theorem numericPairPortsProgram_run
    (first second : ℕ) :
    numericPairPortsProgram.run (first, second) =
      [first, second] := by
  simp [numericPairPortsProgram]

/-- Construct a three-port numeric list from its components. -/
noncomputable def numericTriplePortsProgram :
    Program (ℕ × (ℕ × ℕ)) (List ℕ)
      (prodBitEncoding N (prodBitEncoding N N)) NL :=
  (appendFramedList N).comp
    ((singletonFramedList N).parallel
      numericPairPortsProgram)

/-- Running `numericTriplePortsProgram` on `(first, (second, third))` returns `[first, second,
    third]`. -/
@[simp] theorem numericTriplePortsProgram_run
    (first second third : ℕ) :
    numericTriplePortsProgram.run
        (first, (second, third)) =
      [first, second, third] := by
  simp [numericTriplePortsProgram]

/-- Double a binary natural by the canonical addition program. -/
noncomputable def numericDoubleProgram :
    Program ℕ ℕ N N :=
  add.comp ((Program.identity N).fanout
    (Program.identity N))

/-- The doubling program returns twice its input. -/
@[simp] theorem numericDoubleProgram_run
    (value : ℕ) :
    numericDoubleProgram.run value = 2 * value := by
  simp [numericDoubleProgram]
  omega

/-- Rotation table selected from the complete source-table pair. -/
noncomputable def numericRotationTableProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables NL :=
  projectFirst NL NL

/-- Pairing table selected from the complete source-table pair. -/
noncomputable def numericPairingTableProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables NL :=
  projectSecond NL NL

/-- Context supplied to each indexed row client. -/
noncomputable def numericEntryTablesProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      (List ℕ × List ℕ) Entry Tables :=
  projectFirst Tables (prodBitEncoding N N)

/-- The physical index of the current rotation-table entry. -/
noncomputable def numericEntryDartProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  (projectFirst N N).comp
    (projectSecond Tables (prodBitEncoding N N))

/-- Source dart count is the number of physical rotation-table frames. -/
noncomputable def numericEntryCountProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  (lengthFramedList N).comp
    (numericRotationTableProgram.comp
      numericEntryTablesProgram)

/-- First occurrence in the bijective rotation table gives the preceding
source dart. On arbitrary tables it remains a total numeric operation. -/
noncomputable def numericEntryPreviousProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  (firstIndexFramedList N).comp
    (numericEntryDartProgram.fanout
      (numericRotationTableProgram.comp
        numericEntryTablesProgram))

/-- Running `numericEntryPreviousProgram` on `(tables, (dart, value))` returns `numericPreviousDart
    tables dart`. -/
@[simp] theorem numericEntryPreviousProgram_run
    (tables : List ℕ × List ℕ)
    (dart value : ℕ) :
    numericEntryPreviousProgram.run
        (tables, (dart, value)) =
      numericPreviousDart tables dart := by
  simp [numericEntryPreviousProgram,
    numericEntryDartProgram,
    numericRotationTableProgram,
    numericEntryTablesProgram,
    numericPreviousDart]

/-- The interaction edge name `2n + dart`. -/
noncomputable def numericEntryInteractionProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  add.comp
    ((numericDoubleProgram.comp
      numericEntryCountProgram).fanout
      numericEntryDartProgram)

/-- The incoming head edge name `n + rotation⁻¹(dart)`. -/
noncomputable def numericEntryHeadProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  add.comp
    (numericEntryCountProgram.fanout
      numericEntryPreviousProgram)

/-- One numeric trivalent equality row. -/
noncomputable def numericDartLeftRowProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      NumericRow Entry NR := by
  let ports := numericTriplePortsProgram.comp
    (numericEntryDartProgram.fanout
      (numericEntryInteractionProgram.fanout
        numericEntryHeadProgram))
  exact ((constant Entry N 1).fanout ports).transport
    (fun input => numericDartLeftRow input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [ports, numericDartLeftRow,
        numericEntryInteractionProgram,
        numericEntryHeadProgram,
        numericEntryCountProgram,
        numericEntryDartProgram,
        numericEntryTablesProgram,
        numericRotationTableProgram,
        numericPreviousDart])

/-- Running `numericDartLeftRowProgram` on `(tables, (dart, value))` returns `numericDartLeftRow
    tables dart`. -/
@[simp] theorem numericDartLeftRowProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericDartLeftRowProgram.run
        (tables, (dart, value)) =
      numericDartLeftRow tables dart := rfl

/-- One numeric identity-strand row. -/
noncomputable def numericRotationIdentityRowProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      NumericRow Entry NR := by
  let head := add.comp
    (numericEntryCountProgram.fanout
      numericEntryDartProgram)
  let ports := numericPairPortsProgram.comp
    (numericEntryDartProgram.fanout head)
  exact ((constant Entry N 1).fanout ports).transport
    (fun input => numericRotationIdentityRow input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [head, ports, numericRotationIdentityRow,
        numericEntryCountProgram,
        numericEntryDartProgram,
        numericEntryTablesProgram,
        numericRotationTableProgram])

/-- Running `numericRotationIdentityRowProgram` on `(tables, (dart, value))` returns
    `numericRotationIdentityRow tables dart`. -/
@[simp] theorem numericRotationIdentityRowProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericRotationIdentityRowProgram.run
        (tables, (dart, value)) =
      numericRotationIdentityRow tables dart := rfl

/-- The mate read from the source pairing table. -/
noncomputable def numericEntryPairedProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  (selectFramedListGetD N 0).comp
    (numericEntryDartProgram.fanout
      (numericPairingTableProgram.comp
        numericEntryTablesProgram))

/-- Running `numericEntryPairedProgram` on `(tables, (dart, value))` returns `numericPairedDart
    tables dart`. -/
@[simp] theorem numericEntryPairedProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericEntryPairedProgram.run
        (tables, (dart, value)) =
      numericPairedDart tables dart := by
  simp [numericEntryPairedProgram,
    numericEntryDartProgram,
    numericEntryTablesProgram,
    numericPairingTableProgram,
    numericPairedDart]

/-- The interaction edge name `2n + pairing(dart)`. -/
noncomputable def numericEntryPairedInteractionProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      ℕ Entry N :=
  add.comp
    ((numericDoubleProgram.comp
      numericEntryCountProgram).fanout
      numericEntryPairedProgram)

/-- One numeric interaction row. -/
noncomputable def numericPairedInteractionRowProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      NumericRow Entry NR := by
  let ports := numericPairPortsProgram.comp
    (numericEntryInteractionProgram.fanout
      numericEntryPairedInteractionProgram)
  exact ((constant Entry N 0).fanout ports).transport
    (fun input => numericPairedInteractionRow input.1 input.2.1)
    (by
      intro input
      rcases input with ⟨tables, dart, value⟩
      simp [ports, numericPairedInteractionRow,
        numericEntryInteractionProgram,
        numericEntryPairedInteractionProgram,
        numericEntryCountProgram,
        numericEntryDartProgram,
        numericEntryTablesProgram,
        numericRotationTableProgram,
        numericPairedDart])

/-- Running `numericPairedInteractionRowProgram` on `(tables, (dart, value))` returns
    `numericPairedInteractionRow tables dart`. -/
@[simp] theorem numericPairedInteractionRowProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericPairedInteractionRowProgram.run
        (tables, (dart, value)) =
      numericPairedInteractionRow tables dart := rfl

/-- Emit an interaction row only for the smaller paired dart. The two
candidates are themselves built by standard framed-list programs. -/
noncomputable def numericInteractionBlockProgram :
    Program ((List ℕ × List ℕ) × (ℕ × ℕ))
      (List NumericRow) Entry (listBitEncoding NR) := by
  let condition := lessThan.comp
    (numericEntryDartProgram.fanout
      numericEntryPairedProgram)
  let singleton := (singletonFramedList NR).comp
    numericPairedInteractionRowProgram
  let empty := constant Entry (listBitEncoding NR) []
  exact ((selectByBool (listBitEncoding NR)).comp
    (condition.fanout (singleton.fanout empty))).transport
      (fun input => numericInteractionBlock input.1 input.2.1)
      (by
        intro input
        rcases input with ⟨tables, dart, value⟩
        simp [condition, singleton, empty,
          numericInteractionBlock,
          numericEntryDartProgram,
          numericPairedDart]
        split_ifs with h <;> simp [h])

/-- Running `numericInteractionBlockProgram` on `(tables, (dart, value))` returns
    `numericInteractionBlock tables dart`. -/
@[simp] theorem numericInteractionBlockProgram_run
    (tables : List ℕ × List ℕ) (dart value : ℕ) :
    numericInteractionBlockProgram.run
        (tables, (dart, value)) =
      numericInteractionBlock tables dart := rfl

private theorem mapIdx_ignore_entry
    {α β : Type} (entries : List α) (function : ℕ → β) :
    (entries.mapIdx fun index _ => function index) =
      (List.range entries.length).map function := by
  rw [List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- One equality row per physical rotation-table entry. -/
noncomputable def numericDartLeftRowsProgram :
    Program (List ℕ × List ℕ) (List NumericRow)
      Tables (listBitEncoding NR) :=
  (indexedRetainedWordRow numericDartLeftRowProgram).comp
    ((Program.identity Tables).fanout
      numericRotationTableProgram)

/-- Running `numericDartLeftRowsProgram` on `tables` returns `(List.range tables.1.length).map
    (numericDartLeftRow tables)`. -/
@[simp] theorem numericDartLeftRowsProgram_run
    (tables : List ℕ × List ℕ) :
    numericDartLeftRowsProgram.run tables =
      (List.range tables.1.length).map
        (numericDartLeftRow tables) := by
  simp only [numericDartLeftRowsProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, numericRotationTableProgram,
    projectFirst_run, indexedRetainedWordRow_run,
    numericDartLeftRowProgram_run]
  exact mapIdx_ignore_entry tables.1
    (numericDartLeftRow tables)

/-- One identity row per physical rotation-table entry. -/
noncomputable def numericRotationIdentityRowsProgram :
    Program (List ℕ × List ℕ) (List NumericRow)
      Tables (listBitEncoding NR) :=
  (indexedRetainedWordRow
    numericRotationIdentityRowProgram).comp
    ((Program.identity Tables).fanout
      numericRotationTableProgram)

/-- Running `numericRotationIdentityRowsProgram` on `tables` returns `(List.range
    tables.1.length).map (numericRotationIdentityRow tables)`. -/
@[simp] theorem numericRotationIdentityRowsProgram_run
    (tables : List ℕ × List ℕ) :
    numericRotationIdentityRowsProgram.run tables =
      (List.range tables.1.length).map
        (numericRotationIdentityRow tables) := by
  simp only [numericRotationIdentityRowsProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, numericRotationTableProgram,
    projectFirst_run, indexedRetainedWordRow_run,
    numericRotationIdentityRowProgram_run]
  exact mapIdx_ignore_entry tables.1
    (numericRotationIdentityRow tables)

/-- The indexed host creates one singleton or empty row list per dart;
the audited flattening program removes all empty blocks. -/
noncomputable def numericInteractionRowsProgram :
    Program (List ℕ × List ℕ) (List NumericRow)
      Tables (listBitEncoding NR) :=
  (flattenFramedList NR).comp
    ((indexedRetainedWordRow
      numericInteractionBlockProgram).comp
      ((Program.identity Tables).fanout
        numericRotationTableProgram))

/-- Running `numericInteractionRowsProgram` on `tables` returns `((List.range tables.1.length).map
    (numericInteractionBlock tables)).flatten`. -/
@[simp] theorem numericInteractionRowsProgram_run
    (tables : List ℕ × List ℕ) :
    numericInteractionRowsProgram.run tables =
      ((List.range tables.1.length).map
        (numericInteractionBlock tables)).flatten := by
  simp only [numericInteractionRowsProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, numericRotationTableProgram,
    projectFirst_run, indexedRetainedWordRow_run,
    numericInteractionBlockProgram_run,
    flattenFramedList_run]
  rw [mapIdx_ignore_entry]

/-- Assemble the identity rows before the interaction rows. -/
noncomputable def numericDartRightRowsProgram :
    Program (List ℕ × List ℕ) (List NumericRow)
      Tables (listBitEncoding NR) :=
  (appendFramedList NR).comp
    (numericRotationIdentityRowsProgram.fanout
      numericInteractionRowsProgram)

/-- The right rows program writes the rotation rows followed by the interaction rows. -/
@[simp] theorem numericDartRightRowsProgram_run
    (tables : List ℕ × List ℕ) :
    numericDartRightRowsProgram.run tables =
      (List.range tables.1.length).map
          (numericRotationIdentityRow tables) ++
        ((List.range tables.1.length).map
          (numericInteractionBlock tables)).flatten := by
  simp [numericDartRightRowsProgram]

/-- The edge count `3n`, with `n` read from the physical row count. -/
noncomputable def numericDartEdgeCountProgram :
    Program (List ℕ × List ℕ) ℕ Tables N := by
  let count := (lengthFramedList N).comp
    numericRotationTableProgram
  exact add.comp
    ((numericDoubleProgram.comp count).fanout count)

/-- Running `numericDartEdgeCountProgram` on `tables` returns `3 * tables.1.length`. -/
@[simp] theorem numericDartEdgeCountProgram_run
    (tables : List ℕ × List ℕ) :
    numericDartEdgeCountProgram.run tables =
      3 * tables.1.length := by
  simp [numericDartEdgeCountProgram,
    numericRotationTableProgram]
  omega

/-- Complete standard TM2 program for the total numeric fixed-palette
expansion on arbitrary source table pairs. -/
noncomputable def numericDartExpansionProgram :
    Program (List ℕ × List ℕ) NumericCode
      Tables numericCodeBitEncoding :=
  (numericDartEdgeCountProgram.fanout
    (numericDartLeftRowsProgram.fanout
      numericDartRightRowsProgram)).transport
    numericDartExpansionCode
    (by
      intro tables
      simp [numericDartExpansionCode])

/-- Running `numericDartExpansionProgram` on `tables` returns `numericDartExpansionCode tables`. -/
@[simp] theorem numericDartExpansionProgram_run
    (tables : List ℕ × List ℕ) :
    numericDartExpansionProgram.run tables =
      numericDartExpansionCode tables := rfl

end SymPlGH.Problem.Potts
