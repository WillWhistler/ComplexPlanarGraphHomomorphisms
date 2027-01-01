module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersJointTraces

/-!
# The traces of a product of three opened readers from the joint counit traces on a set of joint pieces
(Lemma 15.17)

Lemma 15.17 (the points of `J` cut by the old copied points), Lemma 15.17 (the dimension
counts of the selected pieces at their supports), Lemma 13.19.

When the joint slices `ρ₃(h) ρ₂(p') ρ₁(p)` vanish off a set `Ω` of joint indices (the joint pieces that meet the cut)
and have the counit traces on `Ω`, the trace of the product of the three opened readers against `M ⊗ 1` is
`d tr(M E_Ω)`, with `E_Ω = Σ_Ω η₁ η₂ η₃ R(p) R(p') R(h)` the support of the piece in the frame
(`FrameResolution.trace_kron_mul_openedReaders₃_on`); likewise on the right through the passage, with the left
multiplications (`FrameResolution.trace_carried_openedReaders₃_on`).

* `Codes.trace_kron_mul_actionReader₃_of_weights`, `Codes.trace_carried₃_mul_kron_of_weights`: the generic forms with
  joint traces `β w(p, p', h)` for any weights `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Even.Record SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Odd.Structure (rightMulM leftMulM)
open scoped Kronecker

variable {G Y P₁ P₂ P₃ : Type} [Fintype G] [DecidableEq G] [Fintype Y] [DecidableEq Y] [Fintype P₁] [Fintype P₂]
  [Fintype P₃]

set_option linter.unusedSimpArgs false in
/-- **The trace of a product of three opened readers from joint traces with weights**: if
`tr(A_p B_p' C_h) = β w(p, p', h)`, the trace against `M ⊗ 1` is `β tr(M Σ w(p, p', h) R(g₁ p) R(g₂ p') R(g₃ h))`. -/
theorem trace_kron_mul_actionReader₃_of_weights (m : Matrix G (G × G) ℂ) (M : Matrix G G ℂ)
    (g₁ : P₁ → G → ℂ) (A : P₁ → Matrix Y Y ℂ) (g₂ : P₂ → G → ℂ) (B : P₂ → Matrix Y Y ℂ)
    (g₃ : P₃ → G → ℂ) (C : P₃ → Matrix Y Y ℂ) (β : ℂ) (w : P₁ × P₂ × P₃ → ℂ)
    (hjoint : ∀ p₁ p₂ p₃, (A p₁ * B p₂ * C p₃).trace = β * w (p₁, p₂, p₃)) :
    ((M ⊗ₖ (1 : Matrix Y Y ℂ)) * (actionReader m g₁ A * actionReader m g₂ B * actionReader m g₃ C)).trace =
      β * (M * ∑ p₁, ∑ p₂, ∑ p₃, w (p₁, p₂, p₃) •
        (rightMulM m (g₁ p₁) * rightMulM m (g₂ p₂) * rightMulM m (g₃ p₃))).trace := by
  rw [trace_kron_mul_actionReader₃]
  simp only [hjoint]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
  simp only [Matrix.mul_assoc]
  ring

/-- **The trace of a product of three carried readers from joint traces with weights**: if
`tr(E¹_p E²_p' E³_h) = β w(p, p', h)`, the trace against `1 ⊗ M` is
`β tr((Σ w(p, p', h) L(g₁ p) L(g₂ p') L(g₃ h)) M)`. -/
theorem trace_carried₃_mul_kron_of_weights (m : Matrix G (G × G) ℂ) (M : Matrix G G ℂ)
    (g₁ : P₁ → G → ℂ) (A : P₁ → Matrix Y Y ℂ) (g₂ : P₂ → G → ℂ) (B : P₂ → Matrix Y Y ℂ)
    (g₃ : P₃ → G → ℂ) (C : P₃ → Matrix Y Y ℂ) (β : ℂ) (w : P₁ × P₂ × P₃ → ℂ)
    (hjoint : ∀ p₁ p₂ p₃, (A p₁ * B p₂ * C p₃).trace = β * w (p₁, p₂, p₃)) :
    ((∑ p, A p ⊗ₖ leftMulM m (g₁ p)) * (∑ p, B p ⊗ₖ leftMulM m (g₂ p)) * (∑ p, C p ⊗ₖ leftMulM m (g₃ p)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ M)).trace =
      β * ((∑ p₁, ∑ p₂, ∑ p₃, w (p₁, p₂, p₃) •
        (leftMulM m (g₁ p₁) * leftMulM m (g₂ p₂) * leftMulM m (g₃ p₃))) * M).trace := by
  rw [trace_carried₃_mul_kron]
  simp only [hjoint]
  simp only [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₃ _ => ?_
  ring

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Structure
open ComplexRecordData (carriedFibre)
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

variable {s₁ s₂ s₃ : σ} (ρ₁ : Matrix Y ((F.code s₁).H × Y) ℂ) (ρ₂ : Matrix Y ((F.code s₂).H × Y) ℂ)
  (ρ₃ : Matrix Y ((F.code s₃).H × Y) ℂ)

end SymPlGH.Evaluation.Odd.Record
