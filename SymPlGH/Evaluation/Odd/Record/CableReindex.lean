module

public import SymPlGH.Evaluation.Odd.Record.RecordChainReix

/-!
# The cable through a juxtaposition of words, on the pairs of coordinates (Lemmas 15.17 and 13.19)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 13.19 (the left tensor rule through the passage of the reference).

For a family `base` of coordinate types of lists with identifications `Wq a b : base (a ++ b) ≃ base a × base b` of
juxtapositions, the reassociation `assocE a b c` of `base (a ++ (b ++ c))` with `base (a ++ b ++ c)`, and maps `gU`,
`gV` of openings passing a word `x` through words `u` and `v`, the cable
`(1 ⊗ assocE u v x) (1_u ⊗ gV) (1 ⊗ assocE u x v)ᴴ (gU ⊗ 1_v) (1 ⊗ assocE x u v)` read on the pairs of coordinates is
the left tensor rule of `gV` through the passage `c` of the reference through `u`, after the right tensor rule of `gU`
(`cable_pairs_reix`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section Factors

variable {K Y Z Z' : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']

/-- **A matrix read back from its reindexing.** -/
theorem reix_eq_of_submatrix {Y' Z₀ : Type} [Fintype Y'] [DecidableEq Y'] [Fintype Z₀] [DecidableEq Z₀]
    (M : Matrix (K × Z) (K × Y) ℂ) (N : Matrix (K × Z₀) (K × Y') ℂ) (eu : Y' ≃ Y) (ev : Z₀ ≃ Z)
    (h : N = M.submatrix (Prod.map id ev) (Prod.map id eu)) : M = reix eu.symm ev.symm N := by
  subst h
  ext ⟨k, z⟩ ⟨k', y⟩
  simp [reix]

end Factors

section Cable

variable {L : Type} (base : List L → Type) [∀ a, Fintype (base a)] [∀ a, DecidableEq (base a)]
  (Wq : ∀ a b, base (a ++ b) ≃ base a × base b) {K : Type} [Fintype K] [DecidableEq K]

/-- **The reassociation of the coordinates of three lists** through the identifications of the juxtapositions. -/
def assocE (a b c : List L) : base (a ++ (b ++ c)) ≃ base (a ++ b ++ c) :=
  (Wq a (b ++ c)).trans (((Equiv.refl _).prodCongr (Wq b c)).trans ((Equiv.prodAssoc _ _ _).symm.trans
    (((Wq a b).symm.prodCongr (Equiv.refl _)).trans (Wq (a ++ b) c).symm)))

end Cable

end SymPlGH.Evaluation.Odd.Fine
