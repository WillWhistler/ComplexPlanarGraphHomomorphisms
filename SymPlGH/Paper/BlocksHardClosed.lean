module

public import SymPlGH.Paper.NormalForm.HardnessBlocks

/-!
# A block of none of the three kinds is `#P`-hard, unconditionally

With the hardness of zero-free blocks with no normal form and of complete
bipartite blocks with no bipartite normal form, a block of the support of none
of the three kinds (`BlockHasForm`) is `#P`-hard, and then so is the matrix.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.GHStatement

variable {q : ℕ}

/-- **A block of none of the three kinds is `#P`-hard.** If the block of the
support of `M` containing `x` is not an isolated colour and has neither a
nonbipartite normal form nor a bipartite normal form between two sides with
zero entries inside each side, the problem of the block is `#P`-hard. -/
theorem isTuringHard_block_of_not_hasForm (P : Presentation q) (x : Fin q)
    (h : ¬ BlockHasForm P.denotation.table (supportBlock P.denotation.table x)) :
    IsTuringHard (blockPresentation P x) :=
  isTuringHard_block_of_not_blockHasForm no_normal_form_is_hard noBipartiteNormalFormIsHard P x h

/-- **If some block of the support is of none of the three kinds, `M` is
`#P`-hard.** -/
theorem isTuringHard_of_not_hasForm (P : Presentation q) (x : Fin q)
    (h : ¬ BlockHasForm P.denotation.table (supportBlock P.denotation.table x)) :
    IsTuringHard P :=
  isTuringHard_of_not_blockHasForm no_normal_form_is_hard noBipartiteNormalFormIsHard P x h

end SymPlGH.Paper
