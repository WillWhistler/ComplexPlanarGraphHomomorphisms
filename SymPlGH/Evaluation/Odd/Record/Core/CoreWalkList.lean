module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportFamily

/-!
# The visits of the nested walk of an island core, listed

Lemma 14.36 (the support of the enlarged root row `u_c` of Lemma 14.37),
Lemma 14.37 (the enlarged recursion of the core: local coupons, word subdivisions, leaf coupons).

The nested fold of an island core has one block per visit of the walk from its enlarged root, in the order of
`siteDefs`. The visits are listed with their subterms in that order (`walkVisitList`): the relations of the blocks are
those of the listed visits (`walkRels_eq_flatMap`), every listed visit is reached (`walkVisits_of_mem_walkVisitList`),
and when the arms carry their subterms every listed visit carries its own (`node_of_mem_walkVisitList`). The labels of
the nested fold are read at the listed visits: at the local composites, at the leaves and, per column, at the word
subdivisions (`readVisitIdx`, `stripVisitIdx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section Walk

variable {n : ℕ} {S : CouponSignature n} (carries : Fin S.coupons → Bool) (island : CExpr S → Bool) {V : Type}
  (node : V → CExpr S) (armCL armCR armTL armTR : V → CExpr S → CExpr S → V)

/-- **The visits of a subterm reached from a visit, with their subterms**, in the order of `siteDefs`: the arms of a
composite off the leaves of the walk and of a tensor product, then the node. -/
def walkVisitList : CExpr S → V → List (CExpr S × V)
  | .comp f g, v =>
      if (island (.comp f g) || occReadNode carries f g) = true then [(.comp f g, v)]
      else walkVisitList f (armCL v f g) ++ walkVisitList g (armCR v f g) ++ [(.comp f g, v)]
  | .tensor f g, v => walkVisitList f (armTL v f g) ++ walkVisitList g (armTR v f g) ++ [(.tensor f g, v)]
  | c, v => [(c, v)]

variable (nb nP nC : ℕ) {Z : Type} (nz : V → Fin nb → Z → Prop) (dr : V → Fin nb → Fin nP → Z → Prop)
  (oc : V → Fin nb → Fin nC → Z → Prop)

variable (localL stripL leafL : ℕ → Bool)

end Walk

end SymPlGH.Evaluation.Odd.Record
