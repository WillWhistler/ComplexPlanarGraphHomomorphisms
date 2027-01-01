module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoContraction
public import SymPlGH.Source.Permutation.PermutationContractionReturn
public import SymPlGH.Source.Permutation.PermutationFirstReturnRightFactor

/-!
# Exact contour order after the printed degree-two move

The two contracted edges rewire their own original dart pairs.
The remaining vertex order first returns after both rewires;
the remaining face order first returns in the untouched face walk.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation

variable {A : Type*} [Fintype A] [DecidableEq A] {S : PermutationSystem A} (M : S.DegreeTwoCut)

/-- The exact original-address return of the spliced primal row. -/
theorem left_firstReturn :
    FirstReturnOnEmbedding ((S.left * swap M.firstMate M.dart) * swap M.secondMate M.nextDart)
      M.after.left M.origin := by
  have first : FirstReturnOnEmbedding (S.left * swap M.firstMate M.dart) M.afterOne.left Subtype.val :=
    S.contractNonloopEdge_left_firstReturn M.firstMate M.dart M.firstMate_ne_dart
  have second : FirstReturnOnEmbedding (M.afterOne.left * swap M.remainingMate M.remainingCentre)
      M.after.left Subtype.val :=
    M.afterOne.contractNonloopEdge_left_firstReturn M.remainingMate M.remainingCentre M.remainingMate_ne_centre
  have reads : ∀ a : M.Intermediate, swap M.secondMate M.nextDart a.val =
      (swap M.remainingMate M.remainingCentre a).val :=
    embedded_swap Subtype.val Subtype.val_injective M.remainingMate M.remainingCentre
  have outside (a : A) (miss : ∀ b : M.Intermediate, a ≠ b.val) : swap M.secondMate M.nextDart a = a :=
    swap_apply_of_ne_of_ne (miss M.remainingMate) (miss M.remainingCentre)
  have rewired := first.mul_right_supported (swap M.secondMate M.nextDart)
    (swap M.remainingMate M.remainingCentre) reads outside
  exact FirstReturnOnEmbedding.trans _ _ _ Subtype.val Subtype.val Subtype.val_injective rewired second

/-- The physical face successor reads the original face scan
with all four retired darts omitted. -/
theorem face_firstReturn :
    FirstReturnOnEmbedding (S.left * S.right) (M.after.left * M.after.right) M.origin := by
  rw [M.face_after_eq_erasePairs]
  exact FirstReturnOnEmbedding.trans _ _ _ Subtype.val Subtype.val Subtype.val_injective
    (erasePair_firstReturn (S.left * S.right) M.firstMate M.dart M.firstMate_ne_dart)
    (erasePair_firstReturn (erasePair (S.left * S.right) M.firstMate M.dart M.firstMate_ne_dart)
      M.remainingMate M.remainingCentre M.remainingMate_ne_centre)

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
