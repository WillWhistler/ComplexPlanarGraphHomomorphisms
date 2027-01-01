module

public import SymPlGH.Even.Direct.Core.CoreWalkMapSig

/-!
# The enlarged root of a core in the expression with its coupons mapped

Lemma 14.22 (the enlarged recursion at the root of an island core), Lemma 14.36, read along a map of
coupon signatures keeping the words of the coupons (the embedding of a datum into the datum with mirrors).

A subterm of an expression at its place is, with its coupons mapped, a subterm of the mapped expression at the same
place (`SubAt.mapSig`), since the map keeps the numbers of tokens and of variables; so the enlarged root `U` of a core
`cl ∘ U` at its first token sits in the mapped expression after the tokens of the closure (`subAt_mapSig_compR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.EvenProg

open SymPlGH.Record.Direct (CExpr length_tokens_mapSig nVars_mapSig)

variable {n : ℕ} {S S' : CouponSignature n} (f : Fin S.coupons → Fin S'.coupons)

/-- **A subterm at its place stays a subterm at its place when the coupons are mapped.** -/
theorem SubAt.mapSig {c : CExpr S} {q v : ℕ} {s : CExpr S} {q' v' : ℕ} (h : SubAt c q v s q' v') :
    SubAt (CExpr.mapSig f c) q v (CExpr.mapSig f s) q' v' := by
  induction h with
  | refl => exact SubAt.refl
  | compL _ ih => exact SubAt.compL ih
  | compR _ ih =>
      have h := SubAt.compR ih
      rw [length_tokens_mapSig, nVars_mapSig] at h
      exact h
  | tens_l _ ih => exact SubAt.tens_l ih
  | tens_r _ ih =>
      have h := SubAt.tens_r ih
      rw [length_tokens_mapSig, nVars_mapSig] at h
      exact h

/-- **The enlarged root of a core sits in the mapped expression after the tokens of its closure**: when the core
`cl ∘ U` is a subterm of `c` at the token `q`, the map of `U` is a subterm of the map of `c` at `q + |cl|`. -/
theorem subAt_mapSig_compR {c cl U : CExpr S} {q : ℕ} (h : ∃ vb, SubAt c 0 0 (.comp cl U) q vb) :
    ∃ w, SubAt (CExpr.mapSig f c) 0 0 (CExpr.mapSig f U) (q + cl.tokens.length) w := by
  obtain ⟨vb, hs⟩ := h
  exact ⟨_, SubAt.mapSig f (SubAt.compR hs)⟩

end SymPlGH.Evaluation.Odd.Record.EvenProg
