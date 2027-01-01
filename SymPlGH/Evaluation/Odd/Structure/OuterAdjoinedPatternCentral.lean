module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCentral
public import SymPlGH.Core.Physical.PhysicalPairsPatternCoproduct

/-!
# The pattern of all the pairs is central for the fused product (Section 13, Lemma 15.17)

Section 13 (for a pattern write `o : 1 → A` for its indicator. Its multiplication is a central
orthogonal projection even in the original algebra. Braided commutativity and naturality at `o` give
`m(o ⊗ I) = m(I ⊗ o)`), Lemma 15.17 (the summand of the position pairs `c`).

* `allPairs_central`: for a code family `F` on two sorts with an outer opening `O`, the pattern of all the pairs at the
  position pairs `c` is central for the fused product: it passes the physical coproduct onto the first factor
  (`pairsPattern_central_left`), the fused product being the adjoint of the coproduct (`fusedMul_eq_fD`). So the
  hypothesis `AllPairsCentral` of the merge decomposition (`eq_sum_mergeCoord_compress`,
  `mergeCoord_range_commute_compress`, `mergeCoord_range_eq_leftMulM`) holds for every family of position pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F)

/-- **The pattern of all the pairs is central for the fused product** (Section 13). -/
theorem allPairs_central (p : ℕ) (c : Fin p → PositionPair F O) : AllPairsCentral F O p c := by
  unfold AllPairsCentral allPairsPattern
  rw [F.fusedMul_eq_fD]
  exact pairsPattern_central_left F.fR F.fR_square F.fR_braid F.fR_adjoint F.fR_fix F.fR_natural p _

end SymPlGH.Evaluation.Odd
