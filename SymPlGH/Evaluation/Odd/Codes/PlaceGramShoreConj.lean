module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramMiddleRange
public import SymPlGH.Evaluation.Odd.Record.CompReaderMiddle

/-!
# The middle identity on the second fused letter by the unitary of the pair (Section 15)

Section 15 (the second fused letter is read along the unitary of the grades of its two
letters), Lemma 15.17. Every matrix on the pair is transported by
`X ↦ U X Uᴴ`.

If the middle of the second fused letter is the middle of the first conjugated by a unitary `U = S₁ ⊗ S₂`,
`Q¹_j = Uᴴ Q_j U`, then the middle identity at every head `D ⊗ 1` and test `B ⊗ 1` passes from the first letter
to the second, with `D' = S₁ D S₁ᴴ` and `B' = S₁ B S₁ᴴ` (`mid_of_conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {H Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- The conjugation of a head or test beside `1` by `S₁ ⊗ S₂` with `S₂` unitary. -/
theorem kronOne_conj_unitary (S₁ D : Matrix Y₁ Y₁ ℂ) (S₂ : Matrix Y₂ Y₂ ℂ) (h₂ : S₂ * S₂ᴴ = 1) :
    (S₁ ⊗ₖ S₂) * (D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (S₁ ⊗ₖ S₂)ᴴ = (S₁ * D * S₁ᴴ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h₂]

/-- **The middle identity passes along the unitary of the pair** (for Lemma 15.17). -/
theorem mid_of_conj (S₁ : Matrix Y₁ Y₁ ℂ) (S₂ : Matrix Y₂ Y₂ ℂ) (h₂ : S₂ * S₂ᴴ = 1)
    (hU : (S₁ ⊗ₖ S₂)ᴴ * (S₁ ⊗ₖ S₂) = 1)
    (Q Q₁ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (hQ : ∀ j, Q₁ j = (S₁ ⊗ₖ S₂)ᴴ * Q j * (S₁ ⊗ₖ S₂))
    (G : Matrix H H ℂ) (k : ℂ)
    (hmid : ∀ (D : Matrix Y₁ Y₁ ℂ) l (B : Matrix Y₁ Y₁ ℂ),
      ∑ j, G j l * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
        k * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace)
    (D : Matrix Y₁ Y₁ ℂ) (l : H) (B : Matrix Y₁ Y₁ ℂ) :
    ∑ j, G j l * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q₁ j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      k * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q₁ l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace := by
  have hcyc : ∀ M : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ, ((S₁ ⊗ₖ S₂) * M * (S₁ ⊗ₖ S₂)ᴴ).trace = M.trace := by
    intro M
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have htr : ∀ j, ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q₁ j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      (((S₁ * D * S₁ᴴ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * Q j *
        ((S₁ * B * S₁ᴴ) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace := by
    intro j
    rw [hQ j, ← kronOne_conj_unitary S₁ D S₂ h₂, ← kronOne_conj_unitary S₁ B S₂ h₂]
    have e : ((S₁ ⊗ₖ S₂) * (D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (S₁ ⊗ₖ S₂)ᴴ * Q j *
        ((S₁ ⊗ₖ S₂) * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * (S₁ ⊗ₖ S₂)ᴴ)) =
        (S₁ ⊗ₖ S₂) * ((D ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * ((S₁ ⊗ₖ S₂)ᴴ * Q j * (S₁ ⊗ₖ S₂)) *
          (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * (S₁ ⊗ₖ S₂)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, hcyc]
  simp only [htr]
  exact hmid _ l _

/-- **The middle action of a conjugated action is the conjugated middle action.** -/
theorem middleAction_conj_pair {Xw : Type} [Fintype Xw] (emb : Matrix Xw H ℂ)
    (A : Xw → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (U : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (l : H) :
    Record.middleAction emb (fun x => Uᴴ * A x * U) l = Uᴴ * Record.middleAction emb A l * U := by
  simp only [Record.middleAction, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

end SymPlGH.Evaluation.Odd.Codes
