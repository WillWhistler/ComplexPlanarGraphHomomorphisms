module

public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The moved right leg of a chart read at one point lives at that point (Lemma 15.17)

Lemma 15.17 (the right leg acts on `Sᵛ` at the matching cut), Lemma 15.17 (the
passage of the pins through a letter is a magic matrix of projections).

For a magic passage with blocks `B_(t s)` and the right leg cut to `t₀`, `R_(s, a) = B_(t₀ s) B_(t₀ s) X_a B_(t₀ s)`
(the form of `cutRAct_legR_of_support` with `Q_s = B_(t₀ s)`), the leg with the pin moved back through `Wᵛ`,
`Σ_s R_(s, a) B_(t s)ᴴ`, is zero unless `t = t₀`, and at `t₀` it is `R̂_a = Σ_s B_(t₀ s) X_a B_(t₀ s)`
(`movedLeg_support`): the blocks in one column are orthogonal. So the action of the coordinates with the moved leg is
in single-pin form with the collapse `C_t = δ_(t t₀)` (`pinForm_of_support`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- **The leg at the cut pin**: `R̂_a = Σ_s B_(t₀ s) X_a B_(t₀ s)`. -/
def supportLeg (B : Matrix (L × P) (P × L) ℂ) (t₀ : P) (X : A → Matrix L L ℂ) (a : A) : Matrix L L ℂ :=
  ∑ s, passageBlock B t₀ s * X a * passageBlock B t₀ s

/-- **The moved right leg of a chart read at one point lives at that point** (Lemma 15.17). -/
theorem movedLeg_support (B : Matrix (L × P) (P × L) ℂ) (hmag : CheckerboardBlockProjections B) (t₀ : P)
    (X : A → Matrix L L ℂ) (t : P) (a : A) :
    ∑ s, passageBlock B t₀ s * (passageBlock B t₀ s * (X a * passageBlock B t₀ s)) * (passageBlock B t s)ᴴ =
      if t = t₀ then supportLeg B t₀ X a else 0 := by
  have hid : ∀ s, passageBlock B t₀ s * passageBlock B t₀ s = passageBlock B t₀ s := fun s => by
    rw [hmag.rowProduct t₀ s s]
    exact ite_eq_left_iff.mpr fun h => absurd rfl h
  have hcol : ∀ s, passageBlock B t₀ s * passageBlock B t s = if t₀ = t then passageBlock B t₀ s else 0 :=
    fun s => hmag.columnProduct s t₀ t
  have e : ∀ s, passageBlock B t₀ s * (passageBlock B t₀ s * (X a * passageBlock B t₀ s)) * (passageBlock B t s)ᴴ =
      if t = t₀ then passageBlock B t₀ s * X a * passageBlock B t₀ s else 0 := fun s => by
    rw [(hmag.hermitian t s).eq, ← Matrix.mul_assoc, hid, Matrix.mul_assoc, Matrix.mul_assoc, hcol]
    by_cases h : t = t₀
    · subst h
      simp [Matrix.mul_assoc]
    · simp [h, Ne.symm h]
  simp only [e]
  by_cases h : t = t₀
  · simp [h, supportLeg]
  · simp [h]

end SymPlGH.Evaluation.Odd.Codes
