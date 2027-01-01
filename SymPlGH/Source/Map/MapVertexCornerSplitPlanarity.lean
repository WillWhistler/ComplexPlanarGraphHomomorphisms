module

public import SymPlGH.Source.Map.MapEulerSurgery
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.Map.MapVertexCornerJoin

/-!
# Splitting one vertex rotation cycle preserves planarity

The `joinVertexCorners` operation exchanges two successors.
When its selected darts lie on the same old vertex cycle, this is a
vertex split. The neutral Euler surgery bound makes the planar case
immediate, without any face-location hypothesis. This is a local
ingredient for excising selected vertices; it does not remove darts.
-/

@[expose] public section

namespace SymPlGH.Source.MapCode

/-- A target swap within one old vertex cycle keeps a planar map
planar, including the case of equal selected darts. -/
theorem joinVertexCorners_isPlanar_of_sameVertexDarts
    (code : MapCode) (hplane : code.IsPlanar)
    (first second : Fin code.dartCount)
    (hsame : (code.rotationPermutation hplane.1).SameCycle
      first second) :
    (code.joinVertexCorners first second).IsPlanar := by
  let hwell := hplane.1
  let system := code.componentPermutationSystem hwell
  let target := code.joinVertexCorners first second
  let htarget := code.joinVertexCorners_wellFormed hwell first second
  have hfirst : system.left.SameCycle first (code.rotation first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecond : system.left.SameCycle second (code.rotation second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hnext : system.left.SameCycle
      (code.rotation first) (code.rotation second) :=
    hfirst.symm.trans (hsame.trans hsecond)
  have hle : target.componentEulerMeasure ≤ code.componentEulerMeasure := by
    rw [code.componentEulerMeasure_eq_eulerPotential_add_edgeCount hwell]
    rw [target.componentEulerMeasure_eq_eulerPotential_add_edgeCount htarget]
    rw [code.joinVertexCorners_componentSystem hwell first second]
    change
      (system.swapLeft (code.rotation first) (code.rotation second)).eulerPotential +
          code.edgeCount ≤
        system.eulerPotential + code.edgeCount
    simpa only [add_comm] using
      add_le_add_right
        (system.eulerPotential_swapLeft_le_of_left_sameCycle hnext)
        code.edgeCount
  have hzero : code.componentEulerMeasure = 0 :=
    (code.isPlanar_iff_componentEulerMeasure_eq_zero hwell).mp hplane
  have hnonnegative : 0 ≤ target.componentEulerMeasure :=
    target.componentEulerMeasure_nonnegative htarget
  apply (target.isPlanar_iff_componentEulerMeasure_eq_zero htarget).mpr
  omega

end SymPlGH.Source.MapCode
