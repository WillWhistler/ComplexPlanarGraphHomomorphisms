module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges

/-!
# The ranges of the merges at the bundle pairs (Section 15)

Section 15 (the copies `c` of `F_R(X)` with orthogonal merges), Lemma 15.17.

For a type of pairs `J` numbered with the pairs of `P` first (`sortedEnum P`):

* `mergeCoord_sorted_range`: **the range of the merge at `(c_B, c_D)` is the range of the merge of the pairs of `P` at
  `c_B` beside the range of the merge of the other pairs at `c_D`**, read through `sortedColEquiv`;
* `mergeCoord_sorted_rangeSum`: **summed over the position pairs of the other pairs, the ranges of the merges of `J`
  are the range of the merge of the pairs of `P` beside the identity on the points of the other pairs**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P]

/-- The merge at `(c_B, c_D)`, read through `sortedColEquiv`, is `(m_(c_B) ⊗ 1) m_(c_D)`. -/
theorem mergeCoord_sortedJoin (cB : {a // P a} → PositionPair F O) (cD : {a // ¬ P a} → PositionPair F O) :
    (mergeCoord F O J (sortedEnum P) (sortedJoin F O P cB cD)).submatrix
        (sortedColEquiv P (F.X false × F.X true) O.k).symm id =
      (mergeCoord F O {a // P a} (Fintype.equivFin _) cB ⊗ₖ
          (1 : Matrix ({a // ¬ P a} → F.X false × F.X true) ({a // ¬ P a} → F.X false × F.X true) ℂ)) *
        mergeCoord F O {a // ¬ P a} (Fintype.equivFin _) cD := by
  have e1 : (fun x : {a // P a} => sortedJoin F O P cB cD x.1) = cB := funext fun x => by simp [sortedJoin, x.2]
  have e2 : (fun x : {a // ¬ P a} => sortedJoin F O P cB cD x.1) = cD := funext fun x => by simp [sortedJoin, x.2]
  rw [mergeCoord_sorted, e1, e2]

end SymPlGH.Evaluation.Odd.Codes
