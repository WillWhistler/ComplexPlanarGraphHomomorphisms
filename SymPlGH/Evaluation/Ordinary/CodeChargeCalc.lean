module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerValueCodeZero
public import SymPlGH.Evaluation.Ordinary.ClassStateCodePass
public import SymPlGH.Evaluation.Ordinary.ProbePasses

@[expose] public section

attribute [local simp] Function.swap

/-!
# Charged states and costates passing the code

Lemma 17.6
and Lemma 17.8. The cabled passage `c` of the code pair over a word is an isometry and keeps the code
(`P_K` is natural for it). So a unit state `v` with code charge `σ`, `c (P_bᵀ ⊗ v) = v ⊗ P_{σ b}ᵀ`,
is also passed as a costate: `(v* ⊗ 1) c (P_bᵀ ⊗ e_x) = conj v(x) P_{σ b}ᵀ` (`costate_passes`).
Both sides of a passage are linear in the code vector, and the code is spanned by the transposed
atoms (`code_induction_transpose`), so the rank-one map `|u⟩⟨v|` between two unit states of equal
code charge is passed by the code (`codePasses_ketBra`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open Matrix
open scoped BigOperators Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (C : CodeAtoms (Fin n))

/-- The inner product of two vectors is kept by an isometry. -/
theorem inner_mulVec_of_isometry {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (U : Matrix κ ι ℂ) (hU : Uᴴ * U = 1) (F G : ι → ℂ) :
    ∑ o, star ((U *ᵥ F) o) * (U *ᵥ G) o = ∑ i, star (F i) * G i := by
  have e : ∑ o, star ((U *ᵥ F) o) * (U *ᵥ G) o = star (U *ᵥ F) ⬝ᵥ (U *ᵥ G) := rfl
  rw [e, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]
  rfl

variable {D C}

/-- The product state of two states on a right-nested word of two words has the product charge,
the first state first. -/
theorem StatePasses.pair {Y W : Word Unit} {t₁ : cI D (codePK C) Y → ℂ} {t₂ : cI D (codePK C) W → ℂ}
    {σ₁ σ₂ : Equiv.Perm C.A} (h₁ : StatePasses D C t₁ σ₁) (h₂ : StatePasses D C t₂ σ₂) :
    StatePasses D C (Y := .tensor Y (.tensor W .empty)) (fun p => t₁ p.1 * (t₂ p.2.1 * 1)) (σ₂ * σ₁) := by
  have h := h₁.tensor D C (h₂.tensor D C (statePasses_empty D C))
  rwa [one_mul] at h

end SymPlGH.Evaluation.Ordinary
