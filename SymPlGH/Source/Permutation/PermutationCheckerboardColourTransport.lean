module

public import SymPlGH.Source.Permutation.PermutationCheckerboardReductionMoves
public import SymPlGH.Source.GeneratedComponentEulerIsomorphism

/-!
# Transport checkerboard colours through a point numbering

An isomorphism intertwines the vertex, edge, and face steps. The two
colours of its target therefore read at the corresponding source darts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.CheckerboardColouring

variable {D E : Type*} {S : PermutationSystem D} {T : PermutationSystem E}

/-- Relabel the shore and face data using a simultaneous isomorphism. -/
def transport (C : S.CheckerboardColouring) (I : S.Isomorphism T) : T.CheckerboardColouring := by
  let e := I.pointEquiv
  have readLeft (d : E) : e.symm (T.left d) = S.left (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,I.left_commutes,e.apply_symm_apply]
  have readRight (d : E) : e.symm (T.right d) = S.right (e.symm d) := by
    apply e.injective
    rw [e.apply_symm_apply,I.right_commutes,e.apply_symm_apply]
  exact {
    shore := C.shore ∘ e.symm
    faceColour := C.faceColour ∘ e.symm
    pairInvolutive := fun d => e.symm.injective (by
      rw [readRight,readRight,C.pairInvolutive])
    shoreAtVertex := fun d => by simp only [Function.comp_apply,readLeft,C.shoreAtVertex]
    shoreAcrossEdge := fun d => by simp only [Function.comp_apply,readRight,C.shoreAcrossEdge]
    colourAtFace := fun d => by
      simp only [Function.comp_apply,Equiv.Perm.mul_apply,readLeft,readRight]
      exact C.colourAtFace (e.symm d)
    colourAcrossEdge := fun d => by simp only [Function.comp_apply,readRight,C.colourAcrossEdge] }

end SymPlGH.Source.PermutationSystem.CheckerboardColouring
