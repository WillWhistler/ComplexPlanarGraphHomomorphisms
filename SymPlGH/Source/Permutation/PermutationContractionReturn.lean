module

public import SymPlGH.Source.Permutation.PermutationEraseFirstReturn
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeContractionEuler

/-!
# A contracted dart pair is a contour rewire and a first return

The rewire crosses that edge at its two original endpoint darts.
The surviving successor is exactly the first return of the rewired
rotation. The untouched side uses ordinary bypass deletion.
-/

@[expose] public section

namespace SymPlGH.Source.PermutationSystem

open Equiv Equiv.Perm Permutation

variable {A : Type*} [DecidableEq A]

/-- A typed contraction deletes its two endpoints after the
literal original-address successor splice. -/
theorem contractNonloopEdge_left_firstReturn
    (S : PermutationSystem A) (a b : A) (different : a ≠ b) :
    FirstReturnOnEmbedding (S.left * swap a b) (S.contractNonloopEdge a b different).left Subtype.val := by
  have rewire : (S.swapLeft (S.left a) (S.left b)).left = S.left * swap a b := by
    ext x
    exact embedded_swap S.left S.left.injective a b x
  change FirstReturnOnEmbedding (S.left * swap a b)
    (erasePair (S.swapLeft (S.left a) (S.left b)).left a b different) Subtype.val
  rw [rewire]
  exact erasePair_firstReturn (S.left * swap a b) a b different

end SymPlGH.Source.PermutationSystem
