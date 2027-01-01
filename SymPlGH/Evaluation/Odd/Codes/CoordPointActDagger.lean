module

public import SymPlGH.Evaluation.Odd.Codes.CoordMidDagger
public import SymPlGH.Evaluation.Odd.Codes.CoordMidSupportUnit

/-!
# The dagger law of the point actions of an action supported at one pin (Lemma 15.17)

Lemma 15.17 (`S` is a `*`-representation; the adjoint of an action inserts the trace-dual
basis), Section 15 (the reader bends).

When the coordinates split as `e w = ((t, a), b)` and act as `δ_(t t₀) R_a ⊗ L_b`, the point actions
`Q_y = Σ_w i(w, y) A_w` bend through the cup of the code, `Q_yᴴ = Σ_c cup(y, c) Q_c`
(`coordPointAct_dagger_of_support`), as soon as the adjoints of the legs are combinations of the legs and the isometry
read at the cut pin bends through the cup.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {W H P A₁ A₂ Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype P]
  [DecidableEq P] [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Y₁] [DecidableEq Y₁]
  [Fintype Y₂] [DecidableEq Y₂]

/-- Three sums, the last moved first. -/
theorem sum_last_first_three {α β γ M : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid M]
    (F : α → β → γ → M) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c :=
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- **The point actions of an action supported at one pin, as a sum over the coordinates there.** -/
theorem coordPointAct_of_support (i : Matrix W H ℂ) (e : W ≃ (P × A₁) × A₂) (t₀ : P) (R : A₁ → Matrix Y₁ Y₁ ℂ)
    (L : A₂ → Matrix Y₂ Y₂ ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (hA : ∀ w, A w = if (e w).1.1 = t₀ then R (e w).1.2 ⊗ₖ L (e w).2 else 0) (y : H) :
    coordPointAct i A y = ∑ a, ∑ b, i (e.symm ((t₀, a), b)) y • (R a ⊗ₖ L b) := by
  unfold coordPointAct
  rw [← Equiv.sum_comp e.symm]
  simp only [hA, Equiv.apply_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t₀ (fun t _ ht => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
    simp [ht]) (fun h => absurd (Finset.mem_univ t₀) h)]
  simp only [ite_true]

end SymPlGH.Evaluation.Odd.Codes
