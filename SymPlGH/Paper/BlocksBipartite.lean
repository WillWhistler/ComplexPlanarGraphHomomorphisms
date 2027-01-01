module

public import SymPlGH.Paper.Blocks
public import SymPlGH.Paper.BipartiteTransfer
public import SymPlGH.Problem.Bipartite.BipartiteSupportBlock

/-!
# A block with bipartite support and the bipartite double of its rectangular part

Let the colours of a presentation split into two sides such that an entry
vanishes exactly when its two colours lie on the same side. The matrix is
then, after reordering the colours side by side, the bipartite double of the
rectangular matrix between the sides, so the two problems have the same value
on every plane multigraph. Hence the problem is in FP exactly when the problem
of that bipartite double is, and exactly when the bipartite problem of the
rectangular matrix is; and the same holds for `#P`-hardness of the problem and
of the bipartite double. The statements are made for any presentation, so in
particular for the presentation of a block of the support (`blockPresentation`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement

variable {q : ℕ} (Q : Presentation q) (side : Fin q → Bool)

/-- The rectangular matrix between the two sides, rows on side `false` and
columns on side `true`. -/
abbrev sideBlock : Fin (bipartiteShoreSize side false) →
    Fin (bipartiteShoreSize side true) → Q.field.K :=
  (bipartiteBlockPresentation Q side).block

/-- With zero entries exactly inside the sides, the problem has the value of
the bipartite double of the rectangular matrix between the sides. -/
theorem value_eq_value_bipartiteDouble
    (support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j) :
    value Q = value (SymPlGH.Paper.bipartiteDouble Q.field (sideBlock Q side)) := by
  have hentry : ∀ i j, Q.interaction.table i j =
      (SymPlGH.Paper.bipartiteDouble Q.field (sideBlock Q side)).interaction.table
        (bipartiteBlockColourEquiv side i) (bipartiteBlockColourEquiv side j) := by
    intro i j
    rw [bipartiteBlock_matrix_relabel Q side support i j]
    show SymPlGH.TwoSorted.symmetricBlock (sideBlock Q side) (bipartiteBlockColourEquiv side i)
        (bipartiteBlockColourEquiv side j) =
      SymPlGH.Paper.blockTable (Matrix.of (sideBlock Q side))
        (finSumFinEquiv.symm (bipartiteBlockColourEquiv side i))
        (finSumFinEquiv.symm (bipartiteBlockColourEquiv side j))
    unfold SymPlGH.TwoSorted.symmetricBlock
    generalize finSumFinEquiv.symm (bipartiteBlockColourEquiv side i) = x
    generalize finSumFinEquiv.symm (bipartiteBlockColourEquiv side j) = y
    cases x <;> cases y <;> rfl
  exact funext (value_eq_of_matrix_relabel Q
    (SymPlGH.Paper.bipartiteDouble Q.field (sideBlock Q side)).interaction
    (bipartiteBlockColourEquiv side) hentry)

/-- **FP of a bipartite block and of the bipartite double of its rectangular
part agree.** -/
theorem hasPolynomialTimeAlgorithm_iff_bipartiteDouble
    (support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j) :
    HasPolynomialTimeAlgorithm Q ↔
      HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble Q.field (sideBlock Q side)) := by
  unfold SymPlGH.GHStatement.HasPolynomialTimeAlgorithm
  rw [value_eq_value_bipartiteDouble Q side support]
  rfl

/-- **`#P`-hardness of a bipartite block and of the bipartite double of its
rectangular part agree.** -/
theorem isTuringHard_iff_bipartiteDouble
    (support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j) :
    IsTuringHard Q ↔
      IsTuringHard (SymPlGH.Paper.bipartiteDouble Q.field (sideBlock Q side)) := by
  unfold SymPlGH.GHStatement.IsTuringHard
  rw [value_eq_value_bipartiteDouble Q side support]
  rfl

/-- **FP of a bipartite block from FP of the bipartite problem of its
rectangular part**, and conversely. -/
theorem hasPolynomialTimeAlgorithm_iff_bare
    (support : ∀ i j, Q.interaction.table i j = 0 ↔ side i = side j) :
    HasPolynomialTimeAlgorithm Q ↔
      SymPlGH.TwoSorted.HasBarePolynomialTimeAlgorithm
        (SymPlGH.TwoSorted.unmarkedPresentation Q.field (sideBlock Q side)) :=
  (hasPolynomialTimeAlgorithm_iff_bipartiteDouble Q side support).trans
    (bipartiteDouble_transfer Q.field (sideBlock Q side)).1

/-- FP of the bipartite double of the rectangular part of a block with
bipartite support gives FP of the block. -/
theorem hasPolynomialTimeAlgorithm_block_of_bipartiteDouble {q : ℕ} (P : Presentation q) (x : Fin q)
    (side : Fin (Fintype.card (SubsetColour q (blockColours P x))) → Bool)
    (support : ∀ i j, (blockPresentation P x).interaction.table i j = 0 ↔ side i = side j)
    (h : HasPolynomialTimeAlgorithm
      (SymPlGH.Paper.bipartiteDouble P.field (sideBlock (blockPresentation P x) side))) :
    HasPolynomialTimeAlgorithm (blockPresentation P x) :=
  (hasPolynomialTimeAlgorithm_iff_bipartiteDouble _ side support).2 h

end SymPlGH.Paper
