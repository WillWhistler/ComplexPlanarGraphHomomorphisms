module

public import SymPlGH.Source.Map.MapFiniteCornerJoinFreshTarget
public import SymPlGH.Source.Map.MapFiniteCornerJoinFreshVertex
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Source.Permutation.PermutationFreshSwapFold
public import SymPlGH.Source.Map.MapDisjointSumMarkedFirstReturn

/-!
# Marked face returns through finite corner joins

When every current rotation target belongs to a fixed marked set,
each physical corner join swaps exactly those two targets in both the
ambient face permutation and its marked first-return permutation.
The statement retains the actual evolving targets; no planarity or
face-validity hypothesis is needed.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Source.Permutation
open Equiv Equiv.Perm

namespace FixedDartMap

/-- Face permutation on the fixed numbered carrier. -/
noncomputable def fixedFacePermutation {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed) : Equiv.Perm (Fin n) :=
  transportPerm (finCongr state.property)
    (state.val.facePermutation hwell)

/-- The fixed face permutation is the face step. -/
theorem fixedFacePermutation_apply {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (dart : Fin n) :
    state.fixedFacePermutation hwell dart = state.faceStep dart := by
  apply Fin.ext
  rfl

/-- The face permutation after a join is the transposition of the two rotation targets composed
    with the old face permutation. -/
theorem join_fixedFacePermutation {n : ℕ}
    (state : FixedDartMap n) (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) :
    (state.join site).fixedFacePermutation
        (state.join_wellFormed hwell site) =
      swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) *
          state.fixedFacePermutation hwell := by
  ext dart
  rw [Equiv.Perm.mul_apply, state.fixedFacePermutation_apply,
    (state.join site).fixedFacePermutation_apply,
    state.join_faceStep]

end FixedDartMap
end SymPlGH.Source
