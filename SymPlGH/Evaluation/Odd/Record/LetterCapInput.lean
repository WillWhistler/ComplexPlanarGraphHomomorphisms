module

public import SymPlGH.Evaluation.Odd.Record.TermAdjointsCaps
public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.PhaseInterface

/-!
# The shaped inputs with natural letter caps

See Section 15.

The records of a compilation are a read tree state followed by a cap system of letter caps whose coupons are natural
(Section 15). A shaped input has natural letter caps when every cap of its cap system is a letter cap and a natural
coupon (`RecordDatum.LetterCapInput`); the entry program of Lemma 15.24 is needed only on such inputs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A shaped input with natural letter caps** (for Theorem 15.1): every cap of its cap system is a letter cap and a
natural coupon. -/
def LetterCapInput (laws : R.Laws) (x : ShapedInput R) : Prop :=
  R.CapsUse R.IsLetterCap x.caps ∧ R.CapsUse (R.NaturalCoupon laws) x.caps

variable {R}

/-- **A shaped input whose expression is a tree state followed by a system of letter caps and a tree state followed by
a system of natural caps has natural letter caps**: the cap system of the input is both. -/
theorem letterCapInput_of_expr_eq (laws : R.Laws) {x : ShapedInput R} {w₁ : List (Fin R.letters)}
    {t₁ : Expr R.signature [] w₁} {c₁ : Expr R.signature w₁ []} (h₁ : x.expr = Expr.comp t₁ c₁)
    (hl : R.CapsUse R.IsLetterCap c₁) {w₂ : List (Fin R.letters)} {t₂ : Expr R.signature [] w₂}
    {c₂ : Expr R.signature w₂ []} (h₂ : x.expr = Expr.comp t₂ c₂) (hn : R.CapsUse (R.NaturalCoupon laws) c₂) :
    R.LetterCapInput laws x := by
  obtain ⟨word, tree, caps, isTree, isCaps, rootLabel, treeLabels, capLabels⟩ := x
  change Expr.comp tree caps = Expr.comp t₁ c₁ at h₁
  change Expr.comp tree caps = Expr.comp t₂ c₂ at h₂
  simp only [Expr.comp.injEq] at h₁ h₂
  obtain ⟨rfl, -, h₁⟩ := h₁
  obtain ⟨rfl, -, h₂⟩ := h₂
  cases h₁
  cases h₂
  exact ⟨hl, hn⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
