module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardForests
public import SymPlGH.Source.Numeric.NumericCheckerboardPrefixColours
public import SymPlGH.Source.Checkerboard.CheckerboardActiveTracks

/-!
# Original checkerboard colours of the marked schedule

The inherited shore and face bits are tied to the same original
dart crosswalk used by both recorded forests.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}

end SymPlGH.Source.MapCode

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode
open SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- The current map and original-dart crosswalk of the marked forest
reader admit precisely the inherited shore and black-side bits. -/
theorem fieldedEvenCheckerboardSchedulePrefix_read_colours (input : FieldedEvenEdgefulInput R)
    (plane : (publicBlockFaceMap input.val.val.graph).IsPlane) (used : List Unit)
    {current : MapCode} (currentPlane : current.IsPlane)
    (origin : Fin current.dartCount → Fin (publicBlockFaceMap input.val.val.graph).dartCount)
    (rows : (fieldedEvenCheckerboardSchedulePrefix R input used).1.2.1 = current.checkerboardMoveRows)
    (read : (publicBlockFaceMap input.val.val.graph).CheckerboardForestRead plane.1
      (fieldedEvenCheckerboardSchedulePrefix R input used) current currentPlane.1 origin) :
    let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
    let original := publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success
    ∃ colour : (current.componentPermutationSystem currentPlane.1).CheckerboardColouring, ∀ d,
      colour.shore d = original.shore (origin d) ∧
      colour.faceColour d = original.faceColour (origin d) := by
  let map := publicBlockFaceMap input.val.val.graph
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run input).val
  let original := publicBlockCheckerboardColouring input.val.val.graph plane.1 seeded.success
  have inherited : CheckerboardCutColours original (fieldedEvenCheckerboardSchedulePrefix R input used).1 :=
    map.numericCheckerboardSchedulePrefix_colours plane original seeded.seed.val used
  exact CheckerboardCutColours.on_rows original inherited currentPlane rows origin read.address

end SymPlGH.Record
