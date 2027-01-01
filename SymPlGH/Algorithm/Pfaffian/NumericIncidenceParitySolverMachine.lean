module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityAddRowsCorrect
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityRowsMachine
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Exact polynomial-time numeric incidence parity solver

The input contains one framed target bit per vertex and one framed pair
of binary endpoint numbers per edge. The program constructs all rows,
performs triangular Boolean elimination, and back-substitutes. Every
stage is a standard two-tape polynomial-time program.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev NumericIncidenceParitySolverMachine.B := boolBitEncoding
open NumericIncidenceParitySolverMachine
abbrev NumericIncidenceParitySolverMachine.LB := listBitEncoding B
abbrev NumericIncidenceParitySolverMachine.R := prodBitEncoding LB B
abbrev NumericIncidenceParitySolverMachine.O := optionBitEncoding R
abbrev NumericIncidenceParitySolverMachine.BS := listBitEncoding O
abbrev NumericIncidenceParitySolverMachine.OB := optionBitEncoding BS
abbrev NumericIncidenceParitySolverMachine.E := prodBitEncoding natBitEncoding natBitEncoding
abbrev LE_numericIncidenceParitySolverMachine := listBitEncoding E
abbrev NumericIncidenceParitySolverMachine.G := prodBitEncoding LB LE_numericIncidenceParitySolverMachine
abbrev NumericIncidenceParitySolverMachine.OV := optionBitEncoding LB

theorem NumericIncidenceParitySolverMachine.emptyBasis_wellShaped (width : ℕ) :
    boolBasisWellShaped (List.replicate width none) := by
  induction width with
  | zero => trivial
  | succ width ih =>
      change boolBasisWellShaped (none :: List.replicate width none)
      exact ih

theorem map_none_eq_replicate
    (edges : List (ℕ × ℕ)) :
    edges.map (fun _ => (none : Option BoolParityRow)) =
      List.replicate edges.length none := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
      simpa [List.replicate_succ] using congrArg (none :: ·) ih

noncomputable def boolBackSubstituteOptionProgram :
    Program (Option BoolParityBasis) (Option (List Bool)) OB OV := by
  let present := optionIsSomeProgram BS
  let basis := optionGetD BS []
  let solve := (optionSomeProgram LB).comp
    (boolBackSubstituteProgram.comp basis)
  let absent := constant OB OV none
  exact ((selectByBool OV).comp
    (present.fanout (solve.fanout absent))).transport
      (fun value => value.map boolBasisBackSubstitute)
      (by
        intro value
        cases value <;>
          simp [present, basis, solve, absent])

@[simp] theorem boolBackSubstituteOptionProgram_run
    (basis : Option BoolParityBasis) :
    boolBackSubstituteOptionProgram.run basis =
      basis.map boolBasisBackSubstitute := rfl

/-- A standard two-tape polynomial-time program for arbitrary finite
numeric vertex-incidence equations over `ZMod 2`. Its result is a bit
list in input edge order, or `none` exactly when no solution exists. -/
noncomputable def solveNumericIncidenceParityProgram :
    Program (List Bool × List (ℕ × ℕ)) (Option (List Bool))
      G OV := by
  let edges := projectSecond LB LE_numericIncidenceParitySolverMachine
  let emptyEntry := constant E O none
  let initialBasis := (mapFramedList emptyEntry).comp edges
  let initial := (optionSomeProgram BS).comp initialBasis
  let rows := numericIncidenceRowsProgram
  let eliminated := boolAddRowsOptionProgram.comp
    (initial.fanout rows)
  exact (boolBackSubstituteOptionProgram.comp eliminated).transport
    (fun input => solveNumericIncidenceParity input.1 input.2)
    (by
      rintro ⟨targets, edgeTable⟩
      change
        ((numericIncidenceRows targets edgeTable).foldl
          (fun state row => boolAddRowsOptionStep (state, row))
          (some (edgeTable.map fun _ =>
            (none : Option BoolParityRow)))).map
          boolBasisBackSubstitute =
            solveNumericIncidenceParity targets edgeTable
      rw [map_none_eq_replicate]
      rw [boolAddRowsOptionFold_eq_basisAddRows
        (List.replicate edgeTable.length none)
        (numericIncidenceRows targets edgeTable)
        (emptyBasis_wellShaped edgeTable.length)
        (by simpa using
          numericIncidenceRows_width targets edgeTable)]
      rfl)

/-- The incidence parity solver program computes the solution of the incidence parity system. -/
@[simp] theorem solveNumericIncidenceParityProgram_run
    (targets : List Bool) (edges : List (ℕ × ℕ)) :
    solveNumericIncidenceParityProgram.run (targets, edges) =
      solveNumericIncidenceParity targets edges := rfl

/-- Every returned bit vector solves the given incidence system. -/
theorem solveNumericIncidenceParityProgram_sound
    (targets : List Bool) (edges : List (ℕ × ℕ))
    (values : List Bool)
    (hresult : solveNumericIncidenceParityProgram.run
      (targets, edges) = some values) :
    NumericIncidenceSolution targets edges values := by
  exact solveNumericIncidenceParity_sound targets edges values
    (by simpa using hresult)

/-- A `none` result certifies that no edge-bit vector solves the
incidence system. -/
theorem solveNumericIncidenceParityProgram_none_no_solution
    (targets : List Bool) (edges : List (ℕ × ℕ))
    (hresult : solveNumericIncidenceParityProgram.run
      (targets, edges) = none) :
    ¬∃ values, NumericIncidenceSolution targets edges values := by
  exact solveNumericIncidenceParity_none_no_solution targets edges
    (by simpa using hresult)

end SymPlGH.Algorithm.Pfaffian
