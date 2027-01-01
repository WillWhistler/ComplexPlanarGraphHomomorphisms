module

public import SymPlGH.Source.Map.MapVertexCornerJoin
public import SymPlGH.Source.Map.MapEulerBound
public import SymPlGH.Source.GeneratedComponents
/-!
# Face access after a cross-face vertex join

When the two chosen rotation targets lie on different old faces, the
vertex-target swap merges precisely those two face cycles.  Every pair
of old darts lying on the respective selected faces can therefore be
accessed on one new face. This gives the local face resource available
after the first attachment of a clause cell.
-/

@[expose] public section

namespace SymPlGH.Source

namespace MapCode

/-- The two selected old face cycles and every pair of their darts
become one new face cycle after the vertex-target swap. -/
theorem joinVertexCorners_sameFace_of_faceMerge
    (code : MapCode) (hwell : code.WellFormed)
    (first second leftPort rightPort : Fin code.dartCount)
    (hseparate : ¬ (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second))
    (hleft : (code.facePermutation hwell).SameCycle
      leftPort (code.rotation first))
    (hright : (code.facePermutation hwell).SameCycle
      rightPort (code.rotation second)) :
    ((code.joinVertexCorners first second).facePermutation
      (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
        leftPort rightPort := by
  let face := code.facePermutation hwell
  let firstTarget := code.rotation first
  let secondTarget := code.rotation second
  have hleftNew :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        leftPort firstTarget :=
    Permutation.sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparate hleft
  have hrightNew :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        rightPort secondTarget :=
    Permutation.sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparate hright
  have hjoin :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        firstTarget secondTarget :=
    Permutation.sameCycle_swap_mul_of_not_sameCycle hseparate
  rw [code.joinVertexCorners_facePermutation hwell first second]
  exact hleftNew.trans (hjoin.trans hrightNew.symm)

end MapCode

end SymPlGH.Source
