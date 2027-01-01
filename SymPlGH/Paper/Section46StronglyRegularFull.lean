module

public import SymPlGH.Paper.TwistedQuadGraph

/-!
# Corollary 46.2 in full

`twistedQuadGraph_stronglyRegular_planarHom_not_iso_full`: for `r ≥ 1` and `g(0) = 0`, the graph of
`g` (adjacency matrix `(J - Q_g)/2`) is strongly regular with the printed parameters, every plane
multigraph has as many homomorphisms to it as to the graph of `0`, and, if `g` has a monomial of
degree at least four, the two graphs are not isomorphic.
-/

@[expose] public section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.Example TwistedQuad

/-- **Corollary 46.2 (strongly regular graphs with equal counts from planar graphs), in full.**
Let `r ≥ 1` and `g(0) = 0`. (i) The graph of `g`, with adjacency matrix `(J - Q_g)/2`, has no
loops, every vertex has `2^(2r-1) - 2^(r-1)` neighbours, any two distinct vertices have
`4^(r-1) - 2^(r-1)` common neighbours, and it is strongly regular with the parameters
`(4^r, 2^(2r-1) - 2^(r-1), 4^(r-1) - 2^(r-1), 4^(r-1) - 2^(r-1))`. (ii) Every plane multigraph
has as many homomorphisms to the graph of `g` as to the graph of `0`. (iii) If `g` has a monomial
of degree at least four, the graph of `g` and the graph of `0` are not isomorphic. -/
theorem twistedQuadGraph_stronglyRegular_planarHom_not_iso_full {r : ℕ} (_hr : 1 ≤ r)
    {g : (Fin r → ZMod 2) → ZMod 2} (hg : g 0 = 0) :
    ((2 : ℤ) • (twistedQuadGraph r g).adjMatrix ℤ = Matrix.of (fun _ _ => 1) - twistedQuad r g ∧
      (∀ x, ¬ (twistedQuadGraph r g).Adj x x) ∧
      (∀ x, (twistedQuadGraph r g).degree x = 2 ^ (2 * r - 1) - 2 ^ (r - 1)) ∧
      (∀ x y, x ≠ y →
        Fintype.card ((twistedQuadGraph r g).commonNeighbors x y) = 4 ^ (r - 1) - 2 ^ (r - 1)) ∧
      (twistedQuadGraph r g).IsSRGWith (4 ^ r) (2 ^ (2 * r - 1) - 2 ^ (r - 1))
        (4 ^ (r - 1) - 2 ^ (r - 1)) (4 ^ (r - 1) - 2 ^ (r - 1))) ∧
    (∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : MultiGraph V E), G.IsPlane →
      multiGraphHomCount G (twistedQuadGraph r g) =
        multiGraphHomCount G (twistedQuadGraph r 0)) ∧
    ((∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) →
      ¬ Nonempty (twistedQuadGraph r g ≃g twistedQuadGraph r 0)) := by
  have hS := isSRGWith_twistedQuadGraph hg
  refine ⟨⟨two_smul_adjMatrix_twistedQuadGraph hg, fun x => (twistedQuadGraph r g).irrefl,
    fun x => hS.regular x, fun x y hxy => ?_, hS⟩,
    fun G hG => multiGraphHomCount_twistedQuadGraph_eq_of_isPlane hg G hG,
    fun hdeg => not_nonempty_twistedQuadGraph_iso hg hdeg⟩
  by_cases hA : (twistedQuadGraph r g).Adj x y
  · exact hS.of_adj x y hA
  · exact hS.of_not_adj hxy hA

/-- **Corollary 46.2 (strongly regular graphs with equal counts from planar graphs).** The printed statement: `twistedQuadGraph_stronglyRegular_planarHom_not_iso_full`. -/
alias twistedQuadGraph_stronglyRegular_planarHom_not_iso := twistedQuadGraph_stronglyRegular_planarHom_not_iso_full

end SymPlGH.Paper
