module

public import SymPlGH.Paper.BipartiteTransfer

/-!
# Theorem 2.3 as reductions in both directions

The bipartite problem of a rectangular matrix `B` and the problem `Pl-GH` of
its bipartite double `bip(B)` reduce to each other: each value is computed in
polynomial time with finitely many queries to the other, in the fixed
rational-coordinate encoding of the values on both sides.

* `bipartiteToDoubleQuery`: the bipartite problem of `B` to `bip(B)`;
* `doubleToBipartiteQuery`: `bip(B)` to the bipartite problem of `B`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Reduction.Exact

variable {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)

/-- **Theorem 2.3, from the bipartite problem to the double.** The value of the
bipartite problem of `B` on a plane bipartite multigraph with its shores is
computed by finitely many queries to `Pl-GH` of `bip(B)`. -/
def bipartiteToDoubleQuery :
    StructuredFiniteQuery SymPlGH.TwoSorted.publicInputBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding (SymPlGH.Paper.bipartiteDouble F B).field.planarHomBasis).toFinEncoding
      (bareValue (unmarkedPresentation F B)) (value (SymPlGH.Paper.bipartiteDouble F B)) :=
  (bipartiteDouble_eq_symmetricBlockPresentation F B).symm ▸
    bareToPublicBlockFieldFiniteQuery (unmarkedPresentation F B)

/-- **Theorem 2.3, from the double to the bipartite problem.** The value of
`Pl-GH` of `bip(B)` on a plane multigraph is computed by finitely many queries
to the bipartite problem of `B`. -/
def doubleToBipartiteQuery :
    StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      SymPlGH.TwoSorted.publicInputBits
      (numberFieldEncoding (SymPlGH.Paper.bipartiteDouble F B).field.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value (SymPlGH.Paper.bipartiteDouble F B)) (bareValue (unmarkedPresentation F B)) :=
  (bipartiteDouble_eq_symmetricBlockPresentation F B).symm ▸
    publicBlockToBareFieldFiniteQuery (unmarkedPresentation F B)

/-- **Theorem 2.3 as reductions.** The bipartite problem of `B` and `Pl-GH` of
`bip(B)` reduce to each other by finite-query reductions. -/
theorem bipartiteDouble_queries :
    Nonempty (StructuredFiniteQuery SymPlGH.TwoSorted.publicInputBits
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (numberFieldEncoding (SymPlGH.Paper.bipartiteDouble F B).field.planarHomBasis).toFinEncoding
      (bareValue (unmarkedPresentation F B)) (value (SymPlGH.Paper.bipartiteDouble F B))) ∧
    Nonempty (StructuredFiniteQuery SymPlGH.GHStatement.publicInputBits.toFinEncoding
      SymPlGH.TwoSorted.publicInputBits
      (numberFieldEncoding (SymPlGH.Paper.bipartiteDouble F B).field.planarHomBasis).toFinEncoding
      (numberFieldEncoding F.planarHomBasis).toFinEncoding
      (value (SymPlGH.Paper.bipartiteDouble F B)) (bareValue (unmarkedPresentation F B))) :=
  ⟨⟨bipartiteToDoubleQuery F B⟩, ⟨doubleToBipartiteQuery F B⟩⟩

end SymPlGH.Paper
