module

public import SymPlGH.Paper.FiniteType.Assembly
public import SymPlGH.Paper.FiniteType.NormalForm
public import SymPlGH.Paper.FiniteType.BlockFRT

/-!
# Theorem E: finite type implies tractability

Let `M` be a symmetric matrix with algebraic entries. If the signature set
`{M}` of planar #CSP has finite type, then `Pl-GH(M)` is computable in
polynomial time. No complexity assumption is made.

Finite type is finite raw type of `M` in ordinary mode (Section 2.5): at every boundary of marks
on one face, distinct or repeated, the values of plane gadgets lie on finitely many lines, zero included.

The proof has four steps: every binary gadget value is flat (parallel
powers); the Normal form lemma makes every support component with at
least two colours a complete looped or complete bipartite block that is,
up to one scalar, a periodic lift; each block inherits finite type; and the
evaluation halves of the two terminal theorems, assembled over the support
components, give the algorithm.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.GHStatement SymPlGH.FiniteType

/-- **Theorem E.** Let `M` be a symmetric matrix with algebraic entries. If the signature set
`{M}` of planar #CSP has finite type (finite raw type in ordinary mode, Section 2.5),
then `Pl-GH(M)` is computable in polynomial time: every exact presentation of `M` has a
polynomial-time algorithm. No complexity assumption is made. -/
theorem hasPolynomialTimeAlgorithm_of_denotation_frt {q : ℕ}
    (M : SymmetricInteraction PlanarCounting.Statement.Qbar q)
    (finite : OrdinaryFRT (Matrix.of M.table)) (P : Presentation q) (hP : P.denotation = M) :
    HasPolynomialTimeAlgorithm P :=
  hasPolynomialTimeAlgorithm_of_denotation_frt_of normalFormLemma submatrix_frt bipartite_block_frt
    M finite P hP

/-- **Theorem E at a presentation**: an exact presentation whose matrix has finite raw type has a
polynomial-time algorithm. -/
theorem hasPolynomialTimeAlgorithm_of_frt {q : ℕ} (P : Presentation q)
    (finite : OrdinaryFRT (Matrix.of P.interaction.table)) : HasPolynomialTimeAlgorithm P :=
  hasPolynomialTimeAlgorithm_of_frt_of normalFormLemma submatrix_frt bipartite_block_frt P finite

end SymPlGH.Paper.FiniteType
