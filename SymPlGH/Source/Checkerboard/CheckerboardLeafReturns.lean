module

public import SymPlGH.Source.Checkerboard.CheckerboardLeafSplice
public import SymPlGH.Source.Permutation.PermutationFirstReturnWord

/-!
# Exact contour order after a leaf move

The attachment edge rewires the primal walk and the other edge
rewires the face walk. In either walk the erased leaf detour passes
through the same four original darts.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.LeafCut

open Equiv Equiv.Perm Permutation

variable {D : Type*} [Fintype D] [DecidableEq D] {S : PermutationSystem D} (M : S.LeafCut)

private theorem return_of_leafPassage
    (old rewired : Perm D) (returned : Perm M.Survivor)
    (splice : ∀ z, M.origin (returned z) = M.spliceTarget (old (M.origin z)))
    (start : ∀ z, rewired (M.origin z) = old (M.origin z))
    (first : rewired M.firstMate = M.nextDart)
    (second : rewired M.nextDart = M.dart)
    (third : rewired M.dart = M.secondMate)
    (fourth : rewired M.secondMate = S.left M.secondMate) :
    FirstReturnOnEmbedding rewired returned M.origin := by
  let arc (z : M.Survivor) : List D :=
    if old (M.origin z) = M.firstMate then [M.firstMate, M.nextDart, M.dart, M.secondMate] else []
  apply firstReturnOnEmbedding_of_chains rewired returned M.origin arc
  · intro z
    by_cases hit : old (M.origin z) = M.firstMate
    · simp [arc, hit, List.isChain_cons_cons, start, first, second, third, fourth,
        splice, spliceTarget]
    · simp [arc, hit, List.isChain_cons_cons, start, splice, spliceTarget]
  · intro z dart inside other
    by_cases hit : old (M.origin z) = M.firstMate
    · simp only [arc, ite_eq_left hit, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl
      · exact (M.origin_ne_firstMate other).symm
      · exact (M.origin_ne_next other).symm
      · exact (M.origin_ne_dart other).symm
      · exact (M.origin_ne_secondMate other).symm
    · simp [arc, hit] at inside

/-- The primal row records the attachment edge as its one forest crossing. -/
theorem left_firstReturn :
    FirstReturnOnEmbedding (S.left * swap M.firstMate M.dart) M.after.left M.origin := by
  apply M.return_of_leafPassage S.left _ _ M.origin_after_left
  · intro z
    rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne (M.origin_ne_firstMate z) (M.origin_ne_dart z)]
  · simp only [Equiv.Perm.mul_apply, swap_apply_left]
  · rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne M.firstMate_ne_next.symm M.dart_ne_next.symm]
    exact M.eligible.1.second_to_first
  · rw [Equiv.Perm.mul_apply, swap_apply_right]
    exact M.eligible.2.2.1
  · rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne M.firstMate_ne_secondMate.symm M.secondMate_ne_dart]

/-- The dual row records the other edge as its one forest crossing. -/
theorem face_firstReturn :
    FirstReturnOnEmbedding ((S.left * S.right) * swap M.secondMate M.nextDart)
      (M.after.left * M.after.right) M.origin := by
  apply M.return_of_leafPassage (S.left * S.right) _ _ M.origin_after_face
  · intro z
    rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne (M.origin_ne_secondMate z) (M.origin_ne_next z)]
  · rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne M.firstMate_ne_secondMate M.firstMate_ne_next]
    exact M.face_firstMate
  · rw [Equiv.Perm.mul_apply, swap_apply_right, Equiv.Perm.mul_apply, M.colouring.pairInvolutive]
    exact M.eligible.1.second_to_first
  · rw [Equiv.Perm.mul_apply, swap_apply_of_ne_of_ne M.secondMate_ne_dart.symm M.dart_ne_next, Equiv.Perm.mul_apply]
    exact M.eligible.2.2.1
  · rw [Equiv.Perm.mul_apply, swap_apply_left, Equiv.Perm.mul_apply]

end SymPlGH.Source.PermutationSystem.LeafCut
