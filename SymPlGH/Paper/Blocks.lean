module

public import SymPlGH.Paper.NormalForm.Defs
public import SymPlGH.Problem.SupportEntrance
public import SymPlGH.Problem.SupportBlockFieldReduction

/-!
# The problem of a matrix and the problems of its support blocks

The blocks of the support of `M` are the classes of colours joined by paths of
nonzero entries (`supportBlock`, read on the matrix over the algebraic numbers).
Each block `C` of a presentation `P` has its own presentation, the restriction of
`P` to the colours of `C` over the same number field (`blockPresentation`).

* `M` is in FP exactly when every block of its support is in FP
  (`hasPolynomialTimeAlgorithm_iff_blocks`).
* If some block of the support is `#P`-hard, so is `M` (`isTuringHard_of_block`).

The first statement holds in both directions. For hardness only the stated
direction is claimed: its converse would also need FP to differ from `#P`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open SymPlGH.GHStatement PlanarCounting.Statement PlanarHom.RootedRestriction

variable {q : ℕ}

/-- The support graph of the matrix over the algebraic numbers is the support
graph of the matrix in its number field: the embedding into the algebraic
numbers keeps exactly the nonzero entries. -/
theorem supportAdjacency_denotation (P : Presentation q) :
    supportAdjacency P.denotation.table = colorSupport P.interaction.table
      P.interaction.symmetric := by
  ext x y
  change (x ≠ y ∧ (P.field.intoQbar (P.interaction.table x y) ≠ 0 ∨
      P.field.intoQbar (P.interaction.table y x) ≠ 0)) ↔ (x ≠ y ∧ P.interaction.table x y ≠ 0)
  rw [P.interaction.symmetric y x, or_self, map_ne_zero]

/-- The block of the support containing `x` is the support component of `x`. -/
theorem supportBlock_denotation_eq_supp (P : Presentation q) (x : Fin q) :
    supportBlock P.denotation.table x =
      ((colorSupport P.interaction.table P.interaction.symmetric).connectedComponentMk x).supp := by
  ext y
  change (supportAdjacency P.denotation.table).Reachable x y ↔ _
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff, supportAdjacency_denotation,
    SimpleGraph.ConnectedComponent.eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

open Classical in
/-- The colours of the block of the support containing `x`, as a finite set. -/
def blockColours (P : Presentation q) (x : Fin q) : Finset (Fin q) :=
  Finset.univ.filter (· ∈ supportBlock P.denotation.table x)

theorem mem_blockColours (P : Presentation q) (x y : Fin q) :
    y ∈ blockColours P x ↔ y ∈ supportBlock P.denotation.table x := by
  simp [blockColours]

/-- The finite set of colours of a block is the library's support block. -/
theorem blockColours_eq_supportBlockFinset (P : Presentation q) (x : Fin q) :
    blockColours P x = supportBlockFinset P
      ((colorSupport P.interaction.table P.interaction.symmetric).connectedComponentMk x) := by
  ext y
  rw [mem_blockColours, mem_supportBlockFinset, supportBlock_denotation_eq_supp]

/-- **The presentation of a block**: the restriction of `P` to the colours of
the block of its support containing `x`, over the same number field. -/
def blockPresentation (P : Presentation q) (x : Fin q) :
    Presentation (Fintype.card (SubsetColour q (blockColours P x))) :=
  P.restrictToFinset (blockColours P x)

/-- **`M` is in FP exactly when every block of its support is.** A
polynomial-time algorithm for `M` gives one for each block, and algorithms for
all blocks give one for `M`. -/
theorem hasPolynomialTimeAlgorithm_iff_blocks (P : Presentation q) :
    HasPolynomialTimeAlgorithm P ↔ ∀ x : Fin q,
      HasPolynomialTimeAlgorithm (blockPresentation P x) := by
  rw [supportBlocks_publicFP_iff]
  constructor
  · intro h x
    rw [blockPresentation, blockColours_eq_supportBlockFinset]
    exact h _
  · intro h c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      have hx := h x
      rwa [blockPresentation, blockColours_eq_supportBlockFinset] at hx

/-- **`M` is `#P`-hard if some block of its support is.** -/
theorem isTuringHard_of_block (P : Presentation q) (x : Fin q)
    (h : IsTuringHard (blockPresentation P x)) : IsTuringHard P := by
  rw [blockPresentation, blockColours_eq_supportBlockFinset] at h
  exact supportBlock_isTuringHard P _ h

/-- **The support-block reduction.** `M` is in FP if every block of its support
is in FP, and `#P`-hard if some block is `#P`-hard. -/
theorem fp_of_blocks_and_hard_of_block (P : Presentation q) :
    ((∀ x : Fin q, HasPolynomialTimeAlgorithm (blockPresentation P x)) →
      HasPolynomialTimeAlgorithm P) ∧
      ((∃ x : Fin q, IsTuringHard (blockPresentation P x)) → IsTuringHard P) :=
  ⟨(hasPolynomialTimeAlgorithm_iff_blocks P).2, fun ⟨x, h⟩ => isTuringHard_of_block P x h⟩

end SymPlGH.Paper
