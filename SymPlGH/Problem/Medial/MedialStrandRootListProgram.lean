module

public import SymPlGH.Problem.Medial.MedialIsingSparseEdgeProgram
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListDedup

/-!
# Physical root list of every medial port

The port successor rows contain two entries for every source dart.
Their physical frames pay for a complete port-index pass. Each index
is mapped to its least-port strand root, then duplicate roots are
removed to give the dense vertex-name dictionary.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Complexity.Structured

abbrev MedialStrandRootListProgram.N := SymPlGH.natBitEncoding
open MedialStrandRootListProgram
abbrev MedialStrandRootListProgram.L := SymPlGH.listBitEncoding N
abbrev MedialStrandRootListProgram.Tables := SymPlGH.prodBitEncoding L L

/-- Root name of every numbered medial port. -/
noncomputable def numericStrandRootNames
    (tables : List ℕ × List ℕ) : List ℕ :=
  (List.range (2 * tables.1.length)).map fun port =>
    numericStrandRootProgram.run (tables, port)

/-- Distinct root names, in first-port order. -/
noncomputable def distinctStrandRootNames
    (tables : List ℕ × List ℕ) : List ℕ :=
  (dedupFramedList N).run (numericStrandRootNames tables)

noncomputable def numericPortRangeProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables L := by
  let portTables := numericStrandPortTablesProgram
  let opposite := (projectFirst L L).comp portTables
  exact unaryRange.comp
    ((framedListLengthUnary N).comp opposite)

/-- Running `numericPortRangeProgram` on `tables` returns `List.range (2 * tables.1.length)`. -/
@[simp] theorem numericPortRangeProgram_run
    (tables : List ℕ × List ℕ) :
    numericPortRangeProgram.run tables =
      List.range (2 * tables.1.length) := by
  simp [numericPortRangeProgram, numericStrandPortTables]

/-- Standard TM2 root name at each physically present port. -/
noncomputable def numericStrandRootNamesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables L :=
  (retainedWordRow numericStrandRootProgram).comp
    ((Program.identity Tables).fanout numericPortRangeProgram)

/-- Running `numericStrandRootNamesProgram` on `tables` returns `numericStrandRootNames tables`. -/
@[simp] theorem numericStrandRootNamesProgram_run
    (tables : List ℕ × List ℕ) :
    numericStrandRootNamesProgram.run tables =
      numericStrandRootNames tables := by
  simp [numericStrandRootNamesProgram,
    numericStrandRootNames]

/-- Standard TM2 dictionary of distinct strand-root names. -/
noncomputable def distinctStrandRootNamesProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables L :=
  (dedupFramedList N).comp numericStrandRootNamesProgram

/-- Running `distinctStrandRootNamesProgram` on `tables` returns `distinctStrandRootNames tables`. -/
@[simp] theorem distinctStrandRootNamesProgram_run
    (tables : List ℕ × List ℕ) :
    distinctStrandRootNamesProgram.run tables =
      distinctStrandRootNames tables := by
  simp [distinctStrandRootNamesProgram,
    distinctStrandRootNames]

end SymPlGH.Medial
