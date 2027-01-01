module

public import SymPlGH.Decision.Spaces.Pair.RegularBim

/-!
# The length of an object in the labels

See Lemma 17.16 and Section 43 (the dimension `p` of the generator).

For a category with pointed labels and finite-dimensional Hom spaces, the length of an object `W` is
`len W = Σ_a dim Hom(L_a, W)`. The isometries of an orthonormal resolution are pairwise orthogonal
(`resolution_orth`: the defect `v_i v_i† - 1 = Σ_{j ≠ i} (v_i v_j†)(v_i v_j†)†` is a sum of nonnegative
multiples of the identity), so composition with their adjoints identifies `Hom(V, W)` with the product
of the `Hom(V, L_{l i})` (`homResolutionEquiv`), and likewise `Hom(V, W ⊗ Z)` with the product of the
`Hom(V, L_{l i} ⊗ Z)`. Hence the length of `W` is the number of terms of any orthonormal resolution
(`len_eq_of_resolution`), the length of `W ⊗ Z` is the sum of the lengths of the `L_{l i} ⊗ Z`
(`len_tensor_eq`), and the bimodule of `W` under the regular realization has dimension at most
`|Lab| · len W · M` when every `L_c ⊗ L_b` has length at most `M` (`regularBim_card_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

namespace PointedLabels

variable (P : PointedLabels d Lab)

/-- **The length of an object**: the total dimension of the arrows from the labels. -/
def len (W : Q) : ℕ := ∑ a, Module.finrank ℂ (P.obj a ⟶ W)

section Family

variable {n : ℕ} {U : Fin n → Q} {W : Q} (u : ∀ i, U i ⟶ W)
  (iso : ∀ i, u i ≫ d.adjoint (u i) = 𝟙 _) (orth : ∀ i j, i ≠ j → u i ≫ d.adjoint (u j) = 0)
  (total : ∑ i, d.adjoint (u i) ≫ u i = 𝟙 W)

end Family

end PointedLabels

end SymPlGH.Evaluation.Symmetric
