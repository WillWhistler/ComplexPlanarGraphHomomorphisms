module

public import SymPlGH.Evaluation.Odd.Selection.ComparisonCharacters

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ranges of the points of the comparison code (Lemma 15.17)

The point `λ` of the opened `J` at `(i, j)` acts by the orthogonal projection of `Y_(ij)` onto
`S_i^v ⊗_(L_i) {}_φ S_j` for an isometric unital algebra isomorphism `φ : L_i → L_j`, and `t_g` acts on `Y_(ij)` by
`T_g(f ⊗ s') := ∑_k f x_k ⊗ y_k s'` (Lemma 15.17).

A point `P_l` under `1_{ab}` is the orthogonal projection onto the joint eigenspace of the generators
`t_g`, `g` in the live set, with the eigenvalues `χ_l(t_g)` (`Points.mulVec_P_eq_iff`). Reading a
vector `v` of `S^v ⊗ S` as the matrix `V = pairMat v`, `V_(ji) = v_(ij)`, from `S` to `S`
(`pairMat_kron_mulVec`: `xᵀ ⊗ x'` acts by `V ↦ x' V x`), the range is the space of the `V` with
`p_b V p_a = V` that intertwine the loops of the two blocks: `V u_{ag} = χ_l(t_g) u_{b,-g}ᴴ V` for
every `g` in the live set (`Points.mulVec_P_eq_iff_intertwines`), the balanced tensor product
`S_a^v ⊗_{L_a} {}_φ S_b` with `φ(u_{ag}) = χ_l(t_g) u_{b,-g}ᴴ`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace LoopSystem

section PairMat

variable {ι : Type}

end PairMat

namespace Points

variable {A : MatchingCutAlgebra} {Z : CentralBlocks A} {S : LoopSystem Z} (Q : S.Points)

end Points

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
