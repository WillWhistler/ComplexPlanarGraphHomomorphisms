module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixSymmetricSupportBadRank
public import SymPlGH.Core.Finite.FiniteGramMatrixRankWitness

/-!
# Connected nonbipartite rank witnesses for symmetric graph matrices

The general-graph nonnegative homomorphism theorem tests the rank of a
single connected support block. A loop in that block rules out a
bipartite support graph. A nonzero minor on four selected states of
that component witnesses its rank without replacing it by the rank of
the full matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- A nonzero diagonal entry is a loop in the support component, so
that component has no two-colouring. -/
theorem symmetricSupportComponent_not_bipartite_of_diagonal
    {d : ℕ} {R : Type*} [Zero R]
    (B : Fin d → Fin d → R) (root : Fin d)
    (hdiag : B root root ≠ 0) :
    ¬ IsBipartiteSymmetricSupportComponent B root := by
  rintro ⟨colour, hcolour⟩
  have h := hcolour root root
    (symmetricSupportComponent_root B root)
    (symmetricSupportComponent_root B root) hdiag
  exact h rfl

/-- A minor supported inside the selected component forces rank at
least two for that component's principal matrix. -/
theorem symmetricPrincipal_rank_two_of_component_minor
    {d : ℕ} {K : Type*} [Field K]
    (B : Fin d → Fin d → K) (root r₀ r₁ c₀ c₁ : Fin d)
    (hr₀ : r₀ ∈ symmetricSupportComponent B root)
    (hr₁ : r₁ ∈ symmetricSupportComponent B root)
    (hc₀ : c₀ ∈ symmetricSupportComponent B root)
    (hc₁ : c₁ ∈ symmetricSupportComponent B root)
    (hminor : B r₀ c₀ * B r₁ c₁ -
      B r₀ c₁ * B r₁ c₀ ≠ 0) :
    2 ≤ (symmetricPrincipalSupportMatrix B root).rank := by
  let r₀' : symmetricSupportComponent B root := ⟨r₀, hr₀⟩
  let r₁' : symmetricSupportComponent B root := ⟨r₁, hr₁⟩
  let c₀' : symmetricSupportComponent B root := ⟨c₀, hc₀⟩
  let c₁' : symmetricSupportComponent B root := ⟨c₁, hc₁⟩
  exact SymPlGH.Core.matrix_rank_two_le_of_minor_ne_zero
    (symmetricPrincipalSupportMatrix B root) r₀' r₁' c₀' c₁' hminor

/-- The directly checkable block hypothesis: a loop and a minor in
its connected support component. -/
theorem symmetricSupport_nonbipartite_rankTwo_of_diagonal_minor
    {d : ℕ} {K : Type*} [Field K]
    (B : Fin d → Fin d → K) (root r₀ r₁ c₀ c₁ : Fin d)
    (hdiag : B root root ≠ 0)
    (hr₀ : r₀ ∈ symmetricSupportComponent B root)
    (hr₁ : r₁ ∈ symmetricSupportComponent B root)
    (hc₀ : c₀ ∈ symmetricSupportComponent B root)
    (hc₁ : c₁ ∈ symmetricSupportComponent B root)
    (hminor : B r₀ c₀ * B r₁ c₁ -
      B r₀ c₁ * B r₁ c₀ ≠ 0) :
    ¬ IsBipartiteSymmetricSupportComponent B root ∧
      2 ≤ (symmetricPrincipalSupportMatrix B root).rank := by
  exact ⟨symmetricSupportComponent_not_bipartite_of_diagonal B root hdiag,
    symmetricPrincipal_rank_two_of_component_minor B root r₀ r₁ c₀ c₁
      hr₀ hr₁ hc₀ hc₁ hminor⟩

end SymPlGH.Problem.GraphMatrix
