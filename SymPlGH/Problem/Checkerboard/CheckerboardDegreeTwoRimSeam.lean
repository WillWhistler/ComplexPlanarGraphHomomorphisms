module

public import SymPlGH.Problem.Checkerboard.CheckerboardAdjacentRimSeam

/-!
# A selected degree-two corner has a genuine shared rim arc

The two opposite neighbours of the selected vertex are distinct.
Its black face therefore cannot turn back in two steps. The
outer chart midpoints of the consecutive corners are different.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Equiv Equiv.Perm Permutation PlanarHom PlanarHom.MultiGraph Set

variable {source current : MapCode} {well : source.WellFormed} {valid : current.WellFormed}
variable {state : NumericCheckerboardScheduleState} {origin : Fin current.dartCount → Fin source.dartCount}
variable {colour : (current.componentPermutationSystem valid).CheckerboardColouring}

private abbrev q := current.rotationPermutation valid
private abbrev f := @q current valid * current.pairingPermutation valid
private abbrev previous (d : Fin current.dartCount) := (f (valid := valid)).symm d
private abbrev mid (d : Fin current.dartCount) := source.checkerboardMidpoint well (origin d)

/-- The degree-two selection condition holds on both darts of
the suppressed vertex, including its black corner flag. -/
theorem degreeTwoMove_rotation {root d : Fin current.dartCount}
    (move : (current.componentPermutationSystem valid).DegreeTwoMove root d) :
    (current.componentPermutationSystem valid).DegreeTwoMove root (current.rotation d) := by
  refine ⟨move.1.next,?_,?_⟩
  · intro same
    exact move.2.1 (TwoDartCycle.sameCycle_next.trans same)
  · have back : current.rotation (current.rotation d) = d := move.1.second_to_first
    change ¬(q (valid := valid)).SameCycle (current.pairing (current.rotation d))
      (current.pairing (current.rotation (current.rotation d)))
    rw [back]
    exact fun same => move.2.2 same.symm

end SymPlGH.Source.MapCode
