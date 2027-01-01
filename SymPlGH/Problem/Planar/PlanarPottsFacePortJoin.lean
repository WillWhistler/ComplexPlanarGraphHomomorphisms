module

public import SymPlGH.Problem.Planar.PlanarPottsVertexCornerJoin

/-!
# Join vertices by their exposed face darts

An exposed face dart names a vertex without requiring the caller to
choose its predecessor in the rotation table. The predecessor is
supplied by the certified rotation permutation. Distinct-vertex and
same-face hypotheses are phrased directly on the exposed darts; the
resulting certified join has the expected exact colour-equality law.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

/-- The rotation predecessor of one displayed face dart. -/
noncomputable def predecessorCorner
    (input : PlanarPottsInput)
    (port : Fin input.val.dartCount) : Fin input.val.dartCount :=
  (input.val.rotationPermutation input.property.1).symm port

/-- Rotating the predecessor corner of a port gives the port. -/
@[simp] theorem rotation_predecessorCorner
    (input : PlanarPottsInput)
    (port : Fin input.val.dartCount) :
    input.val.rotation (predecessorCorner input port) = port := by
  rw [← input.val.rotationPermutation_apply input.property.1]
  exact Equiv.apply_symm_apply _ _

/-- Distinct vertex orbits at the displayed ports imply distinct
vertex orbits at their rotation predecessors. -/
theorem predecessorCorners_separate
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort) :
    ¬(input.val.rotationPermutation input.property.1).SameCycle
      (predecessorCorner input leftPort)
      (predecessorCorner input rightPort) := by
  let rotation := input.val.rotationPermutation input.property.1
  have hleft : rotation.SameCycle
      (predecessorCorner input leftPort) leftPort := by
    have hraw := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation
        (predecessorCorner input leftPort))
    have htarget : rotation (predecessorCorner input leftPort) =
        leftPort := Equiv.apply_symm_apply rotation leftPort
    rw [htarget] at hraw
    exact hraw
  have hright : rotation.SameCycle
      (predecessorCorner input rightPort) rightPort := by
    have hraw := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation
        (predecessorCorner input rightPort))
    have htarget : rotation (predecessorCorner input rightPort) =
        rightPort := Equiv.apply_symm_apply rotation rightPort
    rw [htarget] at hraw
    exact hraw
  intro hpre
  exact hseparate (hleft.symm.trans (hpre.trans hright))

/-- Certified same-face join indexed by the visible darts themselves. -/
noncomputable def joinFacePortsPlanarPottsInput
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      leftPort rightPort) :
    PlanarPottsInput :=
  joinVertexCornersPlanarPottsInput input
    (predecessorCorner input leftPort)
    (predecessorCorner input rightPort)
    (predecessorCorners_separate input leftPort rightPort hseparate)
    (by simpa only [rotation_predecessorCorner] using hsame)

end SymPlGH.Problem
