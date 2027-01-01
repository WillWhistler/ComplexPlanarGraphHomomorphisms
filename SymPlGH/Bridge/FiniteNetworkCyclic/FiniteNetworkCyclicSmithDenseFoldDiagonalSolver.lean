module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotFoldProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalSolverProgram

/-!
# Diagonal-coordinate solver after the paid Smith fold

The source-paid pivot fold prints a rectangular diagonal-profile
matrix. A second standard-TM2 program solves that displayed matrix.
The output coset is in diagonal coordinates; the original-coordinate
claim requires the column-operation transcript and inverse replay.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseFoldDiagonalSolver := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseFoldDiagonalSolver := listBitEncoding N_finiteNetworkCyclicSmithDenseFoldDiagonalSolver
abbrev Row_finiteNetworkCyclicSmithDenseFoldDiagonalSolver := prodBitEncoding NL_finiteNetworkCyclicSmithDenseFoldDiagonalSolver N_finiteNetworkCyclicSmithDenseFoldDiagonalSolver
abbrev Rows_finiteNetworkCyclicSmithDenseFoldDiagonalSolver := listBitEncoding Row_finiteNetworkCyclicSmithDenseFoldDiagonalSolver
noncomputable abbrev FiniteNetworkCyclicSmithDenseFoldDiagonalSolver.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseFoldDiagonalSolver
open FiniteNetworkCyclicSmithDenseFoldDiagonalSolver
noncomputable abbrev FiniteNetworkCyclicSmithDenseFoldDiagonalSolver.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseFoldDiagonalSolver.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseFoldDiagonalSolver PairEncoding

/-- Solve the diagonal matrix printed by the source-paid Smith pivot
fold. This is a total standard TM2 on all encoded inputs. -/
noncomputable def densePivotFoldDiagonalSolverProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program (DenseSystemWord × CosetWord) (Option CosetWord)
      PairEncoding (optionBitEncoding cosetEncoding) := by
  let folded := densePivotFoldProgram p exponent
  let pair : Program _ (DenseSystemWord × CosetWord)
      StateEncoding PairEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDenseFoldDiagonalSolver PairEncoding
  let system : Program _ DenseSystemWord
      PairEncoding DenseEncoding :=
    projectFirst DenseEncoding cosetEncoding
  exact (denseDiagonalSolverProgram (p ^ exponent) hpositive).comp
    (system.comp (pair.comp folded))

/-- The pivot fold diagonal solver computes the solution coset of a dense system. -/
@[simp] theorem densePivotFoldDiagonalSolverProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (initialCoset : CosetWord) :
    (densePivotFoldDiagonalSolverProgram p exponent hpositive).run
        (system, initialCoset) =
      (denseDiagonalSolverProgram (p ^ exponent) hpositive).run
        (((densePivotFoldProgram p exponent).run
          (system, initialCoset)).2.1) := by
  simp only [densePivotFoldDiagonalSolverProgram,
    Program.comp_run, projectSecond_run, projectFirst_run]

/-- Every successful diagonal-coordinate coset is canonical and has
the matrix's declared width. -/
theorem densePivotFoldDiagonalSolverProgram_someValid
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (initialCoset output : CosetWord)
    (hrun : (densePivotFoldDiagonalSolverProgram p exponent
      hpositive).run (system, initialCoset) = some output) :
    output.1 = ((densePivotFoldProgram p exponent).run
        (system, initialCoset)).2.1.1 ∧
      CosetValid (p ^ exponent) output := by
  rw [densePivotFoldDiagonalSolverProgram_run] at hrun
  exact denseDiagonalSolverProgram_someValid
    (p ^ exponent) hpositive _ output hrun

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
