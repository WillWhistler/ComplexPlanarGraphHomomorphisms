module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardMove
public import SymPlGH.Source.Numeric.NumericCheckerboardScheduleGeometry

/-!
# Schedule the checkerboard moves from the marked input

The machine reads the original graph and its computed root. It
prints one edit for each two original edges of the connected map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Complexity.Structured SymPlGH.Algorithm.Pfaffian
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The program scheduling the checkerboard moves of an edgeful even input. -/
def fieldedEvenCheckerboardScheduleProgram :
    Program (FieldedEvenEdgefulInput R) NumericCheckerboardScheduleState
      (fieldedEvenEdgefulInputBits R) numericCheckerboardScheduleStateBits :=
  ((numericCheckerboardScheduleProgram.comp seededCheckerboardMapProgram).restrictInput
    (predicate := HasEvenCheckerboardLaw R)).comp (fieldedEvenCheckerboardSeedProgram R)

/-- The fielded even checkerboard schedule is the numeric checkerboard schedule of the tables of
    the public block face map, started from the seeded state. -/
theorem fieldedEvenCheckerboardScheduleProgram_exact (input : FieldedEvenEdgefulInput R) :
    let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
    (fieldedEvenCheckerboardScheduleProgram R).run input =
      numericCheckerboardScheduleProgram.run
        (numericCheckerboardTables (publicBlockFaceMap input.val.val.graph), seeded.seed.val.val) := by
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  change numericCheckerboardScheduleProgram.run (seededCheckerboardMapProgram.run seeded) = _
  rw [seededCheckerboardMapProgram_exact]
  rfl

/-- The numbered schedule starts on the original marked graph
and stops at the single-vertex code. -/
theorem fieldedEvenCheckerboardScheduleProgram_terminates (input : FieldedEvenEdgefulInput R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) :
    let after := (fieldedEvenCheckerboardScheduleProgram R).run input
    after.1 = ([], (([], []), 0)) ∧
      after.2.length = (publicBlockFaceMap input.val.val.graph).dartCount / 4 := by
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  rw [fieldedEvenCheckerboardScheduleProgram_exact]
  exact (publicBlockFaceMap input.val.val.graph).numericCheckerboardSchedule_terminates plane
    (publicBlockCheckerboardColouring _ plane.1 seeded.success) seeded.seed.val

end SymPlGH.Record
