module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixSchedule
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Constant
public import Mathlib.Tactic

/-!
# Source-paid factor for the lower-triangular crossing cells

Each actual schedule entry pays for one doubling. The program first maps
the framed cell list to one fixed natural marker per cell, then reuses the
geometric fold. It accepts arbitrary explicit cell schedules; composing
with the public graph schedule gives the factor for precisely the boxes
printed by the half-matrix compiler. The output has exactly one more bit
than the number of cells, so a binary vertex count alone cannot hide an
exponential output cost.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram

open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

abbrev N_numberedThreeColouringHalfMatrixCellPowerProgram := natBitEncoding
abbrev NumberedNumberedThreeColouringHalfMatrixCellPowerProgram.Cell := prodBitEncoding N_numberedThreeColouringHalfMatrixCellPowerProgram N_numberedThreeColouringHalfMatrixCellPowerProgram
open NumberedNumberedThreeColouringHalfMatrixCellPowerProgram
abbrev Mark_numberedThreeColouringHalfMatrixCellPowerProgram := prodBitEncoding Cell boolBitEncoding
abbrev Marks_numberedThreeColouringHalfMatrixCellPowerProgram := listBitEncoding Mark_numberedThreeColouringHalfMatrixCellPowerProgram
abbrev NumberedNumberedThreeColouringHalfMatrixCellPowerProgram.Markers := listBitEncoding N_numberedThreeColouringHalfMatrixCellPowerProgram
noncomputable abbrev NumberedNumberedThreeColouringHalfMatrixCellPowerProgram.Graph := numberedThreeColouringBitEncoding

/-- Replace every printed crossing-cell request by one physical marker. -/
noncomputable def cellMarkers :
    Program (List ((ℕ × ℕ) × Bool)) (List ℕ) Marks_numberedThreeColouringHalfMatrixCellPowerProgram Markers :=
  mapFramedList (constant Mark_numberedThreeColouringHalfMatrixCellPowerProgram N_numberedThreeColouringHalfMatrixCellPowerProgram 0)

/-- The cell marker program writes one zero per cell. -/
@[simp] theorem cellMarkers_run
    (cells : List ((ℕ × ℕ) × Bool)) :
    cellMarkers.run cells = cells.map (fun _ => 0) := by
  rfl

/-- One factor two for each entry in an explicitly supplied cell list. -/
noncomputable def explicitCellPower :
    Program (List ((ℕ × ℕ) × Bool)) ℕ Marks_numberedThreeColouringHalfMatrixCellPowerProgram N_numberedThreeColouringHalfMatrixCellPowerProgram :=
  geometricPowerFromFramedLength.comp cellMarkers

/-- The explicit cell power program returns two to the number of cells. -/
@[simp] theorem explicitCellPower_run
    (cells : List ((ℕ × ℕ) × Bool)) :
    explicitCellPower.run cells = 2 ^ cells.length := by
  simp [explicitCellPower]

/-- Compose the physical doubling fold with the costed public
half-matrix schedule, including its occupied-cell flags. -/
noncomputable def graphCellPower :
    Program NumberedThreeColouringGraph ℕ Graph N_numberedThreeColouringHalfMatrixCellPowerProgram :=
  explicitCellPower.comp graphHalfMatrixScheduleProgram

/-- The cell power program returns two to the length of the half-matrix schedule of the graph. -/
@[simp] theorem graphCellPower_run
    (graph : NumberedThreeColouringGraph) :
    graphCellPower.run graph =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length := by
  simp [graphCellPower]

/-- The cell power is positive. -/
theorem graphCellPower_positive
    (graph : NumberedThreeColouringGraph) :
    0 < graphCellPower.run graph := by
  rw [graphCellPower_run]
  positivity

end SymPlGH.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram
