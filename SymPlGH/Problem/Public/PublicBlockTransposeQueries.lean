module

public import SymPlGH.Problem.CrossGeneratorTranspose
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

/-! Transposing both symmetric-block presentations relabels their colours. -/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement

set_option backward.isDefEq.respectTransparency false in
/-- Relabelling both public symmetric blocks leaves a query unchanged. -/
def publicFiniteQueryOfTranspose {l r m n : ℕ} (P : Presentation l r) (Q : Presentation m n)
    (query : PublicFiniteQuery P.transpose.symmetricBlockPresentation Q.transpose.symmetricBlockPresentation) :
    PublicFiniteQuery P.symmetricBlockPresentation Q.symmetricBlockPresentation := by
  unfold PublicFiniteQuery at query ⊢
  rw [value_symmetricBlock_transpose P, value_symmetricBlock_transpose Q] at query
  exact query

end SymPlGH.TwoSorted
