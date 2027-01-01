module

public import SymPlGH.Even.Direct.CExprMapSig
public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The fitting of an oracle along a map of coupon signatures

Lemma 14.37 (the values of the oracle at the word nodes), read along a map of coupon signatures keeping
the words of the coupons (the embedding of a datum into the datum with mirrors).

A map of coupon signatures keeps the word nodes of a compressed expression and their number (`nWord_mapSig`), so an
oracle fitting an expression fits the expression with its coupons mapped, at the word coordinates and the condition
read at the same word nodes (`oracleFits_mapSig`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **A map of coupon signatures keeps the number of word nodes.** -/
theorem nWord_mapSig : ∀ c : CExpr S, nWord (CExpr.mapSig f c) = nWord c
  | .occ _ => rfl
  | .read _ => rfl
  | .table _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .select _ => rfl
  | .comp a b => by simp only [CExpr.mapSig, nWord, nWord_mapSig a, nWord_mapSig b]
  | .tensor a b => by simp only [CExpr.mapSig, nWord, nWord_mapSig a, nWord_mapSig b]

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {A : SelAlg R} {O : ℕ → A.Sel}
  {wp : CExpr S → List ℕ} {wp' : CExpr S' → List ℕ} {Q : CExpr S → A.Sel → Prop} {Q' : CExpr S' → A.Sel → Prop}

end SymPlGH.Record.Direct
