module

public import SymPlGH.Source.Checkerboard.CheckerboardDegreeTwoSplice
public import SymPlGH.Source.Permutation.PermutationContractContourHeads
public import SymPlGH.Source.Permutation.PermutationNonloopEdgeSurvivorSuccessor
public import SymPlGH.Source.Map.MapOrbitPortListLast

/-!
# The degree-two successor at the two original root contours

The two opposite stars are cut at the deleted incident flags. The
new root rotation reads the concatenation of their tails. The
central star supplies the separate host fringe.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.PermutationSystem.DegreeTwoCut

open Equiv Equiv.Perm Permutation MapCode

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : PermutationSystem D} (M : S.DegreeTwoCut)

private theorem portList_cons {n : ℕ} (q : Perm (Fin n)) (start : Fin n) :
    start :: (orbitPortList q start).drop 1 = orbitPortList q start := by
  have live : orbitPortList q start ≠ [] := List.ne_nil_of_length_pos (orbitPortList_nonempty _ _)
  simpa only [List.drop_one,orbitPortList_head] using (List.cons_head_tail live)

end SymPlGH.Source.PermutationSystem.DegreeTwoCut
