module

public import SymPlGH.Complexity.Structured.MalTsevProjectedWitnessRound

/-!
# A fixed number of physical projected-witness rounds

The projected arity is fixed with the language. Consequently the
finite key universe has at most `d^m` elements for domain size `d`
and projected arity `m`. This module composes that many source-paid
rounds while retaining the coordinate-index frame between rounds.

The resulting program is exact on every encoded input. That these rounds
reach the full projected closure on valid inputs is not shown here; the
fixed iteration count alone does not establish that fact.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevProjectedWitnessRounds.F (d : ℕ) := finBitEncoding d
open MalTsevProjectedWitnessRounds
abbrev MalTsevProjectedWitnessRounds.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevProjectedWitnessRounds.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevProjectedWitnessRounds.Indices := listBitEncoding natBitEncoding
abbrev MalTsevProjectedWitnessRounds.Input (d : ℕ) :=
  prodBitEncoding Indices (Rows d)

/-- Pure recurrence corresponding to repeated complete-row rounds. -/
noncomputable def malTsevProjectedWitnessRounds
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) :
    ℕ → List (List (Fin d)) → List (List (Fin d))
  | 0, rows => rows
  | fuel + 1, rows =>
      malTsevProjectedWitnessRounds default operation indices fuel
        (malTsevProjectedWitnessRound default operation
          indices rows)

/-- One round retains the coordinate-index frame for the next. -/
noncomputable def malTsevProjectedWitnessStateStepProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List ℕ × List (List (Fin d)))
      (List ℕ × List (List (Fin d)))
      (Input d) (Input d) :=
  (projectFirst Indices (Rows d)).fanout
    (malTsevProjectedWitnessRoundProgram d default operation)

/-- The state step keeps the indices and performs one projected-witness round. -/
@[simp] theorem malTsevProjectedWitnessStateStepProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d))) :
    (malTsevProjectedWitnessStateStepProgram d default operation).run
      (indices, rows) =
        (indices,
          malTsevProjectedWitnessRound default operation
            indices rows) := by
  simp [malTsevProjectedWitnessStateStepProgram]

/-- Compiled fixed-depth iteration. Its degree may depend on `fuel`,
which must be fixed with the palette rather than encoded in binary. -/
noncomputable def malTsevProjectedWitnessStateRoundsProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    (fuel : ℕ) →
      Program (List ℕ × List (List (Fin d)))
        (List ℕ × List (List (Fin d)))
        (Input d) (Input d)
  | 0 => Program.identity (Input d)
  | fuel + 1 =>
      (malTsevProjectedWitnessStateRoundsProgram d default
        operation fuel).comp
          (malTsevProjectedWitnessStateStepProgram d default
            operation)

/-- The program keeps the indices and performs `fuel` projected-witness rounds. -/
@[simp] theorem malTsevProjectedWitnessStateRoundsProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (fuel : ℕ) (indices : List ℕ)
    (rows : List (List (Fin d))) :
    (malTsevProjectedWitnessStateRoundsProgram d default
      operation fuel).run (indices, rows) =
        (indices,
          malTsevProjectedWitnessRounds default operation
            indices fuel rows) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
      simp [malTsevProjectedWitnessStateRoundsProgram,
        malTsevProjectedWitnessRounds, ih]

/-- Fixed-arity projected-witness iteration, with all row scans
supplied by physical frames. -/
noncomputable def malTsevProjectedWitnessBoundedProgram
    (d projectedArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program (List ℕ × List (List (Fin d)))
      (List (List (Fin d)))
      (Input d) (Rows d) :=
  (projectSecond Indices (Rows d)).comp
    (malTsevProjectedWitnessStateRoundsProgram d default
      operation (d ^ projectedArity))

/-- The program runs `d ^ m` rounds of projected-witness closure, where `m` is the projected arity. -/
@[simp] theorem malTsevProjectedWitnessBoundedProgram_run
    (d projectedArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (rows : List (List (Fin d))) :
    (malTsevProjectedWitnessBoundedProgram d projectedArity
      default operation).run (indices, rows) =
      malTsevProjectedWitnessRounds default operation indices
        (d ^ projectedArity) rows := by
  simp [malTsevProjectedWitnessBoundedProgram]

end SymPlGH.Complexity.Structured
