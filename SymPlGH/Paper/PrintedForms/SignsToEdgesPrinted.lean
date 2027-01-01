module

public import SymPlGH.Problem.Ising.IsingSpinSiteBoundaryBridge
public import SymPlGH.Problem.Ising.IsingSpinInsertionIdentity

/-!
# Lemma 5.3: signs moved to edges

Let `G` be a planar graph and `S` a set of its vertices. If `E₀` is an
`S`-join of `G` (every vertex of `S` meets an odd number of edge ends of `E₀`,
every other vertex an even number), the signed Ising sum `I(G, S; κ)` is the
Ising sum without signs in which the edges of `E₀` have the coupling `-κ` and
all other edges the coupling `κ`. If `G` has no `S`-join, `I(G, S; κ) = 0`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement
open scoped Classical BigOperators

/-- **Lemma 5.3 (signs moved to edges).** For every planar graph `G`, every set
`S` of its vertices (`sites`) and every coupling `κ` (`weight`): if `E₀` is an
`S`-join of `G`, then `I(G, S; κ)` is the Ising sum without signs with the
coupling `-κ` on the edges of `E₀` and `κ` on the other edges; and if `G` has
no `S`-join, then `I(G, S; κ) = 0`. -/
theorem requestedSpinIsingValue_signs_to_edges
    (field : ExactFieldPresentation) (weight : field.K) (input : PlaneGraphInput)
    (sites : Fin input.val.vertices → Bool) :
    (∀ E₀ : Finset (Fin input.val.edges.length),
      SiteBoundary (input.val.toGraph (Classical.choose input.property)) sites E₀ →
        requestedSpinIsingValue field weight input sites =
          signedEdgeIsingValue field weight input (fun edge => decide (edge ∈ E₀))) ∧
    ((¬ ∃ E₀ : Finset (Fin input.val.edges.length),
      SiteBoundary (input.val.toGraph (Classical.choose input.property)) sites E₀) →
        requestedSpinIsingValue field weight input sites = 0) := by
  refine ⟨fun E₀ hE₀ => ?_, fun hnone => ?_⟩
  · have hfilter : (Finset.univ.filter fun edge => decide (edge ∈ E₀) = true) = E₀ := by
      ext edge
      simp
    rw [signedEdgeIsingValue_eq_spinInserted]
    exact requestedSpinIsingValue_eq_spinInserted_of_boundary field weight input sites _
      (by rw [hfilter]; exact hE₀)
  · have : CharZero field.K := Algebra.charZero_of_charZero ℚ field.K
    exact siteInsertedIsingSum_zero_of_no_boundary _ (fun _ => weight) sites hnone

end SymPlGH.GHStatement
