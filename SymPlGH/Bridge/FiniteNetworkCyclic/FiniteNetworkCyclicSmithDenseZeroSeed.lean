module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseFoldDiagonalSolver
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Canonical physical seed for the dense Smith fold

The matrix pivot machine carries a coset word while it edits columns.
The matrix diagonalization does not require that input coset to encode
the starting system's solutions. A canonical zero offset with no
generators supplies a valid same-width seed directly from the unary
matrix width, without adding a witness to the public input.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseZeroSeed := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseZeroSeed := listBitEncoding N_finiteNetworkCyclicSmithDenseZeroSeed
abbrev Row_finiteNetworkCyclicSmithDenseZeroSeed := prodBitEncoding NL_finiteNetworkCyclicSmithDenseZeroSeed N_finiteNetworkCyclicSmithDenseZeroSeed
abbrev Rows_finiteNetworkCyclicSmithDenseZeroSeed := listBitEncoding Row_finiteNetworkCyclicSmithDenseZeroSeed
noncomputable abbrev FiniteNetworkCyclicSmithDenseZeroSeed.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseZeroSeed
open FiniteNetworkCyclicSmithDenseZeroSeed

/-- One physically printed zero per unary dimension marker. -/
noncomputable def denseZeroSeedOffsetProgram :
    Program ℕ (List ℕ) unaryNatBitEncoding NL_finiteNetworkCyclicSmithDenseZeroSeed :=
  (mapFramedList (constant unitBitEncoding N_finiteNetworkCyclicSmithDenseZeroSeed 0)).comp unaryMarkers

/-- The zero seed offset is the zero word of the width. -/
@[simp] theorem denseZeroSeedOffsetProgram_run (width : ℕ) :
    denseZeroSeedOffsetProgram.run width =
      List.replicate width 0 := by
  simp [denseZeroSeedOffsetProgram, unaryMarkers]

/-- Build the complete same-width seed coset from a physical dense
matrix source. All rows are generated from unary width markers. -/
noncomputable def denseZeroSeedCosetProgram :
    Program DenseSystemWord CosetWord DenseEncoding cosetEncoding := by
  let width : Program _ ℕ DenseEncoding unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseZeroSeed
  let binaryWidth : Program _ ℕ DenseEncoding N_finiteNetworkCyclicSmithDenseZeroSeed :=
    unaryToBinary.comp width
  let offset : Program _ (List ℕ) DenseEncoding NL_finiteNetworkCyclicSmithDenseZeroSeed :=
    denseZeroSeedOffsetProgram.comp width
  let empty : Program _ (List (List ℕ)) DenseEncoding
      (listBitEncoding NL_finiteNetworkCyclicSmithDenseZeroSeed) :=
    constant DenseEncoding (listBitEncoding NL_finiteNetworkCyclicSmithDenseZeroSeed) []
  exact binaryWidth.fanout (offset.fanout empty)

/-- The seed program returns the zero offset with no generators. -/
@[simp] theorem denseZeroSeedCosetProgram_run
    (system : DenseSystemWord) :
    denseZeroSeedCosetProgram.run system =
      (system.1, (List.replicate system.1 0, [])) := by
  rcases system with ⟨width, rows⟩
  simp [denseZeroSeedCosetProgram]

/-- The printed seed is canonical for every positive modulus and
has the matrix's exact declared width. -/
theorem denseZeroSeedCosetProgram_valid
    (modulus : ℕ) (system : DenseSystemWord)
    (hpositive : 0 < modulus) :
    (denseZeroSeedCosetProgram.run system).1 = system.1 ∧
      CosetValid modulus
        (denseZeroSeedCosetProgram.run system) := by
  rw [denseZeroSeedCosetProgram_run]
  refine ⟨rfl, hpositive, by simp, ?_, by simp, ?_⟩
  · intro value hvalue
    have hzero : value = 0 := by
      simpa using (List.mem_replicate.mp hvalue).2
    omega
  · simp

/-- Run the paid pivot fold and diagonal-coordinate solver from a
canonical seed computed from the supplied matrix alone. -/
noncomputable def denseZeroSeedFoldDiagonalSolverProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program DenseSystemWord (Option CosetWord)
      DenseEncoding (optionBitEncoding cosetEncoding) := by
  let input : Program _ DenseSystemWord
      DenseEncoding DenseEncoding :=
    Program.identity DenseEncoding
  exact (densePivotFoldDiagonalSolverProgram p exponent
    hpositive).comp (input.fanout denseZeroSeedCosetProgram)

/-- The zero seed solver computes the solution coset of a dense system. -/
@[simp] theorem denseZeroSeedFoldDiagonalSolverProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) :
    (denseZeroSeedFoldDiagonalSolverProgram p exponent
      hpositive).run system =
      (densePivotFoldDiagonalSolverProgram p exponent
        hpositive).run
          (system, (system.1,
            (List.replicate system.1 0, []))) := by
  simp [denseZeroSeedFoldDiagonalSolverProgram]

/-- A successful source-only run prints a canonical coset at the
original declared width. -/
theorem denseZeroSeedFoldDiagonalSolverProgram_someValid
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrun : (denseZeroSeedFoldDiagonalSolverProgram p exponent
      hpositive).run system = some output) :
    output.1 = system.1 ∧
      CosetValid (p ^ exponent) output := by
  rw [denseZeroSeedFoldDiagonalSolverProgram_run] at hrun
  have hresult := densePivotFoldDiagonalSolverProgram_someValid
    p exponent hpositive system
      (system.1, (List.replicate system.1 0, [])) output hrun
  have hseed := (denseZeroSeedCosetProgram_valid
    (p ^ exponent) system hpositive).2
  rw [denseZeroSeedCosetProgram_run] at hseed
  have hwidth :
      (densePivotFoldState p exponent
        (min system.1 system.2.length) system
          (system.1, (List.replicate system.1 0, []))).2.1.1 =
        system.1 := by
    obtain ⟨_, _, _, hwidth, _, _, _, _⟩ :=
      densePivotFoldState_invariants p exponent
        (min system.1 system.2.length) system
        (system.1, (List.replicate system.1 0, []))
        hp hexponent hvalid hseed rfl (Nat.le_refl _)
    exact hwidth
  rw [densePivotFoldProgram_run p exponent system
    (system.1, (List.replicate system.1 0, [])) hp
    hexponent hvalid hseed rfl] at hresult
  exact ⟨hresult.1.trans hwidth, hresult.2⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
