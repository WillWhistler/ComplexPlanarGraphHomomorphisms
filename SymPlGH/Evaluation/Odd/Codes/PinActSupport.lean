module

public import SymPlGH.Evaluation.Odd.Codes.PinLegSupport
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSlices

/-!
# The pin sum of an action whose right leg is read at one point (Lemma 15.17)

See Lemma 15.17.

An action with the pin moved, `Σ_s G_s (B_(t s)ᴴ ⊗ 1)`, whose terms are `G_s = R_s ⊗ L` with
`R_s = B_(t₀ s) B_(t₀ s) X B_(t₀ s)`, is `δ_(t t₀) R̂ ⊗ L` (`pinAct_of_support`), `R̂` the leg at the cut pin
(`supportLeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- The Kronecker product distributes over finite sums in the first factor. -/
alias sum_kronecker_pinAct := SymPlGH.Evaluation.Odd.Codes.sum_kronecker_coordMid

/-- **The pin sum of an action whose right leg is read at one point lives at that point** (Lemma 15.17):
`Σ_s (R_s ⊗ L)(B_(t s)ᴴ ⊗ 1) = δ_(t t₀) R̂ ⊗ L` for `R_s = B_(t₀ s) B_(t₀ s) X_a B_(t₀ s)`. -/
theorem pinAct_of_support {Y₁ : Type} [Fintype Y₁] [DecidableEq Y₁] (B : Matrix (L × P) (P × L) ℂ)
    (hmag : CheckerboardBlockProjections B) (t₀ t : P) (X : A → Matrix L L ℂ) (a : A) (Lb : Matrix Y₁ Y₁ ℂ)
    (Act : Matrix (L × Y₁) (L × Y₁) ℂ) (G : P → Matrix (L × Y₁) (L × Y₁) ℂ) (R : P → Matrix L L ℂ)
    (as : P → A) (Ls : P → Matrix Y₁ Y₁ ℂ)
    (hApp : Act = ∑ s, G s * ((passageBlock B t s)ᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)))
    (hG : ∀ s, G s = R s ⊗ₖ Ls s)
    (hR : ∀ s, R s = passageBlock B t₀ s * (passageBlock B t₀ s * (X (as s) * passageBlock B t₀ s)))
    (has : ∀ s, as s = a) (hLs : ∀ s, Ls s = Lb) :
    Act = (if t = t₀ then supportLeg B t₀ X a else 0) ⊗ₖ Lb := by
  have e1 : ∀ s, G s * ((passageBlock B t s)ᴴ ⊗ₖ (1 : Matrix Y₁ Y₁ ℂ)) =
      (passageBlock B t₀ s * (passageBlock B t₀ s * (X a * passageBlock B t₀ s)) * (passageBlock B t s)ᴴ) ⊗ₖ
        Lb := fun s => by
    rw [hG, hR, has, hLs, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [hApp]
  simp only [e1]
  rw [← sum_kronecker_pinAct, movedLeg_support B hmag t₀ X t a]

end SymPlGH.Evaluation.Odd.Codes
