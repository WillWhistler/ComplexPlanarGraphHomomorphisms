module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenOracleTurns

/-!
# The turns of a word subdivision begin with the turns of its strip coupon

Lemma 14.34 (the turns of the oracle at the word nodes), Lemma 14.37.

The turns of the oracle at a word subdivision are those of its strip coupon followed by those of the rest, and where the
oracle fits the subdivision the turns of the strip coupon are as many as its word coordinates
(`oracleTurns_strip_split`). Turns paired at the strip coupon are then paired in the turns of the subdivision in the
form of the diagonal of `RouteStripRows.stripDiag_of_coupon`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ}
  {S : CouponSignature n} {wp : CExpr S → List ℕ} {A : SelAlg R} {O : ℕ → A.Sel} {Q : CExpr S → A.Sel → Prop}

/-- **The turns of a word subdivision begin with the turns of its strip coupon** (Lemma 14.37), as many as its word
coordinates where the oracle fits the subdivision, and the turns `k` and `2m - 1 - k` of the strip coupon, where they
exist and agree, give that form of the turns of the subdivision. -/
theorem oracleTurns_strip_split {l : ℕ} {a b w₁ w₂ : ℕ × Bool} {Cc : CExpr S} {off m : ℕ}
    (hfit : OracleFits wp A O Q (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) off)
    (hpair : ∀ k < m, ∃ t, (selTurns hr (A.den (O off)))[k]? = some t ∧
      (selTurns hr (A.den (O off)))[2 * m - 1 - k]? = some t) :
    ∃ τ rest, oracleTurns hr A O (.comp (.table l a b) (.tensor (.identity w₁) (.tensor Cc (.identity w₂)))) off =
        τ ++ rest ∧ τ.length = (wp (.table l a b)).length ∧
      ∀ k < m, ∃ t, τ[k]? = some t ∧ τ[2 * m - 1 - k]? = some t := by
  refine ⟨selTurns hr (A.den (O off)), _, rfl, ?_, hpair⟩
  rw [length_selTurns]
  exact hfit.1.1

end SymPlGH.Evaluation.Odd.Record
