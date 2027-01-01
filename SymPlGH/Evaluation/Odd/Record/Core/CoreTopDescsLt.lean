module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreTopLabels

/-!
# The tokens of the descriptors of the top labels lie in the expression

Lemma 14.36, Theorem 14.1 (the programs of the record).

A descriptor of a top label of a visited core is at a token of a site of the walk of the core over its enlarged root,
and the enlarged root is a subterm of the expression, so its token lies below the number of the tokens of the
expression (`coreTopDescs_tok_lt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct (CExpr)
open EvenProg (SubAt rootAt)

section Descs

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (island islC : CExpr S → Bool) (kindAt : ℕ → ℕ)

/-- **The token of a descriptor of a top label of the visited cores lies in the expression.** -/
theorem coreTopDescs_tok_lt (c : CExpr S) (ρ₀ σ₀ : H) {d : ℕ × ℕ × H}
    (hd : d ∈ (visitedCores inProgram outP carries island c ρ₀ σ₀).flatMap
      (coreTopDescs inProgram outP carries islC kindAt)) :
    d.2.1 < c.tokens.length := by
  obtain ⟨y, hy, hdy⟩ := List.mem_flatMap.mp hd
  unfold coreTopDescs at hdy
  obtain ⟨ts, hts, hd'⟩ := List.mem_flatMap.mp hdy
  split_ifs at hd' with hk
  · rw [List.mem_singleton] at hd'
    subst hd'
    have h1 := ((coreVisitSites_props inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2).1 ts hts).2
    obtain ⟨cl, q, v, -, -, -, hU⟩ := visitedCores_place inProgram outP carries island hy
    have h2 := subAt_tokens_le hU
    simp only
    omega
  · simp at hd'

end Descs

end SymPlGH.Evaluation.Odd.Record
