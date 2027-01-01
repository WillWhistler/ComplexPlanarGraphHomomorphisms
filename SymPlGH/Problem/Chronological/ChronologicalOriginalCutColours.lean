module

public import SymPlGH.Problem.Fielded.FieldedCheckerboardChronologicalEdit

/-!
# The original pairing and outside colour at a chronological cut

Every live row reads the original edge involution. The protected
outside corner retains the black bit of the source seed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev ChronologicalOriginalCutColours.Input := FieldedEvenEdgefulInput R
open ChronologicalOriginalCutColours
abbrev ChronologicalOriginalCutColours.source (x : Input R) := publicBlockFaceMap x.val.val.graph
abbrev ChronologicalOriginalCutColours.trace (x : Input R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

/-- The actual current root has the source seed's black face. -/
theorem fieldedEvenCheckerboardTraceProgram_blackRoot (x : Input R) (plane : (source R x).IsPlane)
    (clock : ℕ) (active : clock < (trace R x).length)
    (C : FieldedCheckerboardCutRead (source R x) plane.1 ((trace R x).get ⟨clock,active⟩)) :
    C.colour.faceColour C.root = true := by
  let step := (trace R x).get ⟨clock,active⟩
  let used := List.replicate clock ()
  let seeded := ((fieldedEvenCheckerboardSeedProgram R).run x).val
  let original := publicBlockCheckerboardColouring x.val.val.graph plane.1 seeded.success
  have bit := (source R x).numericCheckerboardSchedulePrefix_rootBit plane original seeded.seed.val used
  change CheckerboardRootBit original (original.faceColour seeded.seed.val)
    (fieldedEvenCheckerboardSchedulePrefix R x used).1 at bit
  have before : step.1.1 = fieldedEvenCheckerboardSchedulePrefix R x used :=
    (fieldedEvenCheckerboardTraceProgram_prefixes R x plane clock active).1
  have rootBit : CheckerboardRootBit original (original.faceColour seeded.seed.val) step.1.1.1 := before.symm ▸ bit
  have originalBit := CheckerboardRootBit.on_rows original rootBit C.plane C.root C.rows C.rootRead C.origin C.forest.address
  rw [C.faceRead]
  exact originalBit.trans (show original.faceColour seeded.seed.val = true from seeded.seed.property)

end SymPlGH.Record
