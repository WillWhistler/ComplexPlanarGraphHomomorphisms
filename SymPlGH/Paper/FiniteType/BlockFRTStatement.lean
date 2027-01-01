module

public import SymPlGH.FiniteType.Basic

/-!
# Finite raw type of the blocks of a matrix: statements

A gadget of a block differs from a gadget of the whole matrix only in
its closed components, which contribute one scalar (possibly zero). On a
component that contains a mark, every colouring with a nonzero weight
stays in the support component of the colour of that mark. So the
tensors of a block at a fixed boundary are scalar multiples of
restrictions of tensors of the whole matrix, and finite raw type passes
to every union of support components. In sorted mode the shore at one
mark fixes the shore of every vertex of its component, so the sorted
tensors of a bipartite block are again scalar multiples of restrictions
of tensors of the whole matrix, or zero.
-/

@[expose] public section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.FiniteType

/-- **Finite raw type of a closed colour set.** If a set of colours, given
as the range of an injective map `e`, is closed under the support of `M`
(a nonzero entry has both colours inside the set or both outside), then
finite raw type of `M` gives finite raw type of `M` restricted to the set. -/
def SubmatrixFRT : Prop :=
  ∀ {C D K : Type} [Fintype C] [Fintype D] [Field K] (M : Matrix C C K) (e : D → C),
    Function.Injective e → (∀ x y, M x y ≠ 0 → (x ∈ Set.range e ↔ y ∈ Set.range e)) →
      OrdinaryFRT M → OrdinaryFRT (M.submatrix e e)

/-- **Finite raw type of a bipartite block.** If every nonzero entry of `M`
joins the two shores of `side`, then finite raw type of `M` gives sorted
finite raw type of its rectangular block, for any numbering of the two
shores. -/
def BipartiteBlockFRT : Prop :=
  ∀ {C L R K : Type} [Fintype C] [Fintype L] [Fintype R] [Field K] (M : Matrix C C K)
    (side : C → Bool) (eL : L ≃ {x // side x = false}) (eR : R ≃ {x // side x = true}),
    (∀ x y, M x y ≠ 0 → side x ≠ side y) → OrdinaryFRT M →
      SortedFRT (Matrix.of fun i j => M (eL i).1 (eR j).1)

end SymPlGH.Paper.FiniteType
