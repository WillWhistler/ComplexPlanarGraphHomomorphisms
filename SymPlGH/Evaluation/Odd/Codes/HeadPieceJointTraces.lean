module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramSupport
public import SymPlGH.Even.Record.ResolvedReaders

/-!
# The traces of a product of three opened readers from the joint counit traces (Section 15)

Lemma 15.17, Lemma 13.1 (the powers rule), Lemma 13.19 (opened points).

For a product `Σ R(g₁ p) ⊗ A_p · Σ R(g₂ p') ⊗ B_p' · Σ R(g₃ h) ⊗ C_h` of three opened readers on `K ⊗ Y`:

* `trace_kron_mul_actionReader₃`: its trace against `M ⊗ 1` is
  `Σ tr(M R(g₁ p) R(g₂ p') R(g₃ h)) tr(A_p B_p' C_h)`;
* `trace_kron_mul_actionReader₃_of_joint`: if `tr(A_p B_p' C_h) = β u₁(p) u₂(p') u₃(h)` and the right
  multiplications by the images sum to the identity with the weights `u`, the trace is `β tr M`;
* `trace_joint_eq_counit_of_powers`: the joint family `ρ₃(h) ρ₂(p') ρ₁(p)` of three families with unit laws has the
  joint counit traces `d conj(η₁ η₂ η₃)` when its Gram has finitely many power rays, it is independent modulo a
  support fixing the joint weights, and `d |η|² = |Y|` (the powers rule);
* `trace_kron_mul_actionReader₃_of_counits`: with the adjoint slices as the three families of matrices, the trace of
  the product against `M ⊗ 1` is `d tr M`.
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

/-- Reversing the order of three finite sums. -/
theorem sum_rev₃ {M : Type} [AddCommMonoid M] (f : P₁ → P₂ → P₃ → M) :
    ∑ p₃, ∑ p₂, ∑ p₁, f p₁ p₂ p₃ = ∑ p₁, ∑ p₂, ∑ p₃, f p₁ p₂ p₃ := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]

/-- **The trace of a product of three opened readers against `M ⊗ 1`**. -/
theorem trace_kron_mul_actionReader₃ (m : Matrix G (G × G) ℂ) (M : Matrix G G ℂ)
    (g₁ : P₁ → G → ℂ) (A : P₁ → Matrix Y Y ℂ) (g₂ : P₂ → G → ℂ) (B : P₂ → Matrix Y Y ℂ)
    (g₃ : P₃ → G → ℂ) (C : P₃ → Matrix Y Y ℂ) :
    ((M ⊗ₖ (1 : Matrix Y Y ℂ)) * (actionReader m g₁ A * actionReader m g₂ B * actionReader m g₃ C)).trace =
      ∑ p₁, ∑ p₂, ∑ p₃, (M * rightMulM m (g₁ p₁) * rightMulM m (g₂ p₂) * rightMulM m (g₃ p₃)).trace *
        (A p₁ * B p₂ * C p₃).trace := by
  unfold actionReader
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine (Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_).trans
    (sum_rev₃ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.trace_kronecker, Matrix.mul_assoc M, Matrix.mul_assoc M, Matrix.mul_assoc (rightMulM m (g₁ p₁))]

/-- **The trace of a product of three carried readers against `1 ⊗ M`**: for `C_i = Σ_h E^i_h ⊗ L(g_i h)` on `Y ⊗ K`,
`tr(C₁ C₂ C₃ (1 ⊗ M)) = Σ tr(E¹_p E²_p' E³_h) tr(L(g₁ p) L(g₂ p') L(g₃ h) M)`. -/
theorem trace_carried₃_mul_kron (m : Matrix G (G × G) ℂ) (M : Matrix G G ℂ)
    (g₁ : P₁ → G → ℂ) (A : P₁ → Matrix Y Y ℂ) (g₂ : P₂ → G → ℂ) (B : P₂ → Matrix Y Y ℂ)
    (g₃ : P₃ → G → ℂ) (C : P₃ → Matrix Y Y ℂ) :
    ((∑ p, A p ⊗ₖ leftMulM m (g₁ p)) * (∑ p, B p ⊗ₖ leftMulM m (g₂ p)) * (∑ p, C p ⊗ₖ leftMulM m (g₃ p)) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ M)).trace =
      ∑ p₁, ∑ p₂, ∑ p₃, (A p₁ * B p₂ * C p₃).trace *
        (leftMulM m (g₁ p₁) * leftMulM m (g₂ p₂) * leftMulM m (g₃ p₃) * M).trace := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine (Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun p₁ _ => ?_).trans
    (sum_rev₃ _)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.trace_kronecker]

variable [DecidableEq P₁] [DecidableEq P₂] [DecidableEq P₃]

end SymPlGH.Evaluation.Odd.Codes
