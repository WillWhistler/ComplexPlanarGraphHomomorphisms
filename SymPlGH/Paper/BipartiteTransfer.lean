module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Problem.TwoSorted.TwoSortedBareHardness
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicAlgorithmIff
public import SymPlGH.Problem.TwoSorted.TwoSortedBareBridgeTransport

/-!
# The two sides of a rectangular block

For a rectangular matrix `B` with rows `[l]` and columns `[r]`, two problems
are attached to `B`. The *bipartite problem* of `B` takes a plane bipartite
multigraph with its two shores given, and sums over the assignments of rows to
the left shore and columns to the right shore the product of `B` over the
edges (`SymPlGH.TwoSorted.bareValue`). The problem of the *bipartite double*
`bip(B)` is the planar graph-homomorphism problem of the symmetric matrix
`(0 B; Bᵀ 0)` on `l + r` colours (`SymPlGH.Paper.bipartiteDouble`).

Each of these problems is in FP if the other is, and each is `#P`-hard if the
other is (`bipartiteDouble_transfer`). The hardness of the bipartite problem is
`#P`-hardness under polynomial-time adaptive oracle reductions, in the fixed
encodings of its plane inputs and of its values
(`SymPlGH.TwoSorted.IsBareStructuredHard`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted

variable {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)

/-- The bipartite double of `B` is the symmetric presentation of the block
`B` with empty palettes of unary fields. -/
theorem bipartiteDouble_eq_symmetricBlockPresentation :
    SymPlGH.Paper.bipartiteDouble F B = (unmarkedPresentation F B).symmetricBlockPresentation := by
  have htab : (fun i j => SymPlGH.Paper.blockTable (Matrix.of B) (finSumFinEquiv.symm i)
      (finSumFinEquiv.symm j)) = symmetricBlock B := by
    funext i j
    unfold symmetricBlock
    generalize finSumFinEquiv.symm i = x
    generalize finSumFinEquiv.symm j = y
    cases x <;> cases y <;> rfl
  have key : ∀ (t t' : Fin (l + r) → Fin (l + r) → F.K) (s : ∀ i j, t i j = t j i)
      (s' : ∀ i j, t' i j = t' j i), t = t' →
        (⟨F, ⟨t, s⟩⟩ : SymPlGH.GHStatement.Presentation (l + r)) = ⟨F, ⟨t', s'⟩⟩ := by
    rintro t t' s s' rfl
    rfl
  exact key _ _ _ _ htab

/-- **FP passes from the bipartite problem of `B` to `bip(B)`.** -/
theorem hasPolynomialTimeAlgorithm_bipartiteDouble_of_bipartite
    (h : HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B)) :
    HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) := by
  rw [bipartiteDouble_eq_symmetricBlockPresentation]
  exact (bareAlgorithm_iff_publicBlockAlgorithm _).1 h

/-- **FP passes from `bip(B)` to the bipartite problem of `B`.** -/
theorem hasBarePolynomialTimeAlgorithm_of_bipartiteDouble
    (h : HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B)) :
    HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B) := by
  rw [bipartiteDouble_eq_symmetricBlockPresentation] at h
  exact (bareAlgorithm_iff_publicBlockAlgorithm _).2 h

/-- **`#P`-hardness passes from the bipartite problem of `B` to `bip(B)`.** -/
theorem isTuringHard_bipartiteDouble_of_bipartite
    (h : IsBareStructuredHard (unmarkedPresentation F B)) :
    IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) := by
  rw [bipartiteDouble_eq_symmetricBlockPresentation]
  exact (publicBlock_isTuringHard_iff_bareStructuredHard _).2 h

/-- **`#P`-hardness passes from `bip(B)` to the bipartite problem of `B`.** -/
theorem isBareStructuredHard_of_bipartiteDouble
    (h : IsTuringHard (SymPlGH.Paper.bipartiteDouble F B)) :
    IsBareStructuredHard (unmarkedPresentation F B) := by
  rw [bipartiteDouble_eq_symmetricBlockPresentation] at h
  exact (publicBlock_isTuringHard_iff_bareStructuredHard _).1 h

/-- **The two sides of a rectangular block.** The problem of the bipartite
double `bip(B)` and the bipartite problem of `B` are each in FP if the other
is, and each `#P`-hard if the other is. -/
theorem bipartiteDouble_transfer :
    (HasPolynomialTimeAlgorithm (SymPlGH.Paper.bipartiteDouble F B) ↔
        HasBarePolynomialTimeAlgorithm (unmarkedPresentation F B)) ∧
      (IsTuringHard (SymPlGH.Paper.bipartiteDouble F B) ↔
        IsBareStructuredHard (unmarkedPresentation F B)) :=
  ⟨⟨hasBarePolynomialTimeAlgorithm_of_bipartiteDouble F B,
      hasPolynomialTimeAlgorithm_bipartiteDouble_of_bipartite F B⟩,
    ⟨isBareStructuredHard_of_bipartiteDouble F B, isTuringHard_bipartiteDouble_of_bipartite F B⟩⟩

end SymPlGH.Paper
