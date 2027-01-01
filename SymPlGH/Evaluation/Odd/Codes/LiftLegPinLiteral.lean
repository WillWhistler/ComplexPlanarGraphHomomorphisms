module

public import SymPlGH.Evaluation.Odd.Codes.CoordHalfSquare
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Core.Code.CodeDiagramWordCrossingMatrix

/-!
# The lifted passage of a right leg through a literal pin, contracted against a column (Lemma 15.17)

See Lemma 15.17.

When the coordinates split as `e w = ((t, a₁), a₂)` and the passage of the right leg is the successive passage of a
pin passage `p` and a passage `c` of the coordinates `a₁`, with the pin literal at `t₀`
(`p (t₀, k) (g, u) = [k = g] [u = t₀]`), the lifted passage at a row of pin `t₀`, contracted against any column `φ`
of the coordinates, is the passage `c` contracted against `φ` at pin `t₀` and second factor `a₂`
(`liftLegPass_pinLiteral_contract`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {W P A₁ A₂ H : Type} [Fintype W] [DecidableEq W] [Fintype P] [DecidableEq P] [Fintype A₁]
  [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype H] [DecidableEq H]

/-- **The lifted passage through a literal pin, contracted against a column, at a row of the literal pin.** -/
theorem liftLegPass_pinLiteral_contract (e : W ≃ (P × A₁) × A₂) (p : Matrix (P × H) (H × P) ℂ)
    (c : Matrix (A₁ × H) (H × A₁) ℂ) (t₀ : P)
    (hL : ∀ k g u, p (t₀, k) (g, u) = if k = g ∧ u = t₀ then 1 else 0) (φ : W → ℂ) (a₁ : A₁) (a₂ : A₂)
    (y y₁ : H) :
    ∑ w, φ w * liftLegPass e (successiveCarrierPassage p c) (e.symm ((t₀, a₁), a₂), y) (y₁, w) =
      ∑ w₁, φ (e.symm ((t₀, w₁), a₂)) * c (a₁, y) (y₁, w₁) := by
  rw [← Fintype.sum_equiv e.symm (fun z => φ (e.symm z) *
      liftLegPass e (successiveCarrierPassage p c) (e.symm ((t₀, a₁), a₂), y) (y₁, e.symm z))
    (fun w => φ w * liftLegPass e (successiveCarrierPassage p c) (e.symm ((t₀, a₁), a₂), y) (y₁, w))
    (fun _ => rfl)]
  simp only [liftLegPass, Equiv.apply_symm_apply, Fintype.sum_prod_type, successiveCarrierPassage_apply, hL]
  simp only [ite_and, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single t₀ (fun x _ hx => by simp only [hx, ite_false, Finset.sum_const_zero])
    (fun h => absurd (Finset.mem_univ t₀) h)]
  simp only [ite_true]

/-- **The lifted passage through a literal pin after a relabelling of the coordinates**, in the coordinates of the pin
and the two factors (`c` relabels, `e` splits). -/
theorem reindex_liftLegPass_pinLiteral_contract {W' : Type} [Fintype W'] [DecidableEq W'] (c : W' ≃ W)
    (e : W ≃ (P × A₁) × A₂) (p : Matrix (P × H) (H × P) ℂ) (q : Matrix (A₁ × H) (H × A₁) ℂ) (t₀ : P)
    (hL : ∀ k g u, p (t₀, k) (g, u) = if k = g ∧ u = t₀ then 1 else 0) (φ : W' → ℂ) (a : A₁ × A₂) (y y₁ : H) :
    ∑ w, φ w * reindexCarrierPassage c (liftLegPass e (successiveCarrierPassage p q))
        (((c.trans e).trans (Equiv.prodAssoc _ _ _)).symm (t₀, a), y) (y₁, w) =
      ∑ w₁, φ (((c.trans e).trans (Equiv.prodAssoc _ _ _)).symm (t₀, (w₁, a.2))) * q (a.1, y) (y₁, w₁) :=
  liftLegPass_pinLiteral_contract (c.trans e) p q t₀ hL φ a.1 a.2 y y₁

end SymPlGH.Evaluation.Odd.Codes
