module

public import SymPlGH.Evaluation.Odd.Fine.OpenedStrandLaws
public import SymPlGH.Evaluation.Odd.Fine.PassesLiteral
public import SymPlGH.Evaluation.Odd.Fine.PassingComponent
public import SymPlGH.Evaluation.Frames.CompressTensor
public import SymPlGH.Core.SuccessivePassageInterchange

/-!
# A passing component passes the tensor of two carriers it passes (Section 15)

Lemma 15.16 (the components pass every word), Lemma 13.19 and Section 15.

A vector `w` of the reference is passed literally by a passage `c` when `c (w ⊗ y) = y ⊗ w`, in
entries `LitPass c w`. A literal passage of `w` by two passages is kept by their succession
(`lit_successive`). A passing projection `z` of the reference is passed literally on `z η` by every
carrier it passes (`passingProj_seed`), and a central element passed literally passes the carrier
(`passesCarrier_of_literal`). So on a slot resolution a component passing two carriers passes their
tensor, whose compressed passage is the succession (`passesCarrier_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

section Literal

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [DecidableEq Z]

/-- A vector of the reference passed literally by a passage. -/
def LitPass (c : Matrix (Y × X) (X × Y) ℂ) (w : Matrix X Unit ℂ) : Prop :=
  ∀ y' t y₁, ∑ x, c (y', t) (x, y₁) * w x () = if y' = y₁ then w t () else 0

/-- A passage that is pass-natural for the unit carrier passes `w` literally. -/
theorem litPass_of_natural {c : Matrix (Y × X) (X × Y) ℂ} {w : Matrix X Unit ℂ}
    (nat : MatrixPassNatural unitCarrierPassage c w) : LitPass c w := by
  intro y' t y₁
  unfold MatrixPassNatural at nat
  have e := congrFun (congrFun nat (y', t)) ((), y₁)
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, unitCarrierPassage,
    Matrix.kroneckerMap_apply, mul_comm, eq_comm] using e

/-- **A vector passed literally by two passages is passed literally by their succession.** -/
theorem lit_successive {c₁ : Matrix (Y × X) (X × Y) ℂ} {c₂ : Matrix (Z × X) (X × Z) ℂ}
    {w : Matrix X Unit ℂ} (h₁ : LitPass c₁ w) (h₂ : LitPass c₂ w) :
    LitPass (successiveCarrierPassage c₁ c₂) w := by
  rintro ⟨x₁, y₁⟩ t ⟨x₀, y₀⟩
  simp only [successiveCarrierPassage_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ h, ∑ x, c₁ (x₁, h) (x, x₀) * c₂ (y₁, t) (h, y₀) * w x () =
      c₂ (y₁, t) (h, y₀) * (if x₁ = x₀ then w h () else 0) := by
    intro h
    rw [← h₁ x₁ h x₀, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [e, mul_ite, mul_zero]
  by_cases hx : x₁ = x₀
  · subst hx
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    simpa [mul_comm] using h₂ y₁ t y₀
  · simp [hx]

end Literal

section Tensor

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)

include hV hp in
/-- **A component passing two carriers passes their tensor.** -/
theorem passesCarrier_tensor {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (P : F.Carrier Y) (Q : F.Carrier Z)
    (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
    (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ)) :
    PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ) := by
  have laws := R.specialDaggerFrobenius
  have lProgram := litPass_of_natural (passingProj_seed (laws := laws) (R.compPass_unitary' _).2 pP
    (compPass_unitK R P))
  have lQ := litPass_of_natural (passingProj_seed (laws := laws) (R.compPass_unitary' _).2 pQ
    (compPass_unitK R Q))
  have l := lit_successive lProgram lQ
  rw [← CodeFamily.compPass_tensor R P Q] at l
  exact passesCarrier_of_literal laws (R.compPass_unitary' _).1 (R.compPass_mul' _) hp hV.central l

end Tensor

end SymPlGH.Evaluation.Odd.Fine
