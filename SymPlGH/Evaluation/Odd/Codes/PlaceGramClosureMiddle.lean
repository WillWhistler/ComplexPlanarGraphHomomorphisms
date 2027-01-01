module

public import SymPlGH.Evaluation.Odd.Codes.PlaceGramColumns

/-!
# The closure of the head traces from the middle, through the first passage (Lemma 15.17)

Lemma 15.17 (the passed partition
`Θ_h = Σ_l Q_l (S_(l h) ⊗ 1)`: the point brought past the first letter and acted on in the middle).

For slices passed through the first letter, `R_h = Σ_l Q_l (S_(l h) ⊗ 1)`, and columns `g` with `U = g gᴴ`:

* `middleTrace`: the functional `B ↦ tr(F Q_l (B ⊗ 1))` on first-wire matrices;
* `rowMoment_of_middle`: if `U` commutes with the passage (`Σ_l U_(l h) S_(j l) = Σ_l U_(j l) S_(l h)`, the
  naturality of the marginal and of its adjoint) and the middle closes (`Σ_j U_(j l) tr(F Q_j (B ⊗ 1)) =
  k tr(F Q_l (B ⊗ 1))`), then `Σ_g U_(g h) tr(F R_g) = k tr(F R_h)` (`close_through_passage`);
* `closure_of_middle`: with a self-adjoint head, self-adjoint columns under it and `k` real, the closure of the head
  traces by the columns (`closure_of_rowMoment`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix
open scoped Kronecker

variable {H Y₁ Y₂ : Type} [Fintype H] [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The middle trace functional** `B ↦ tr(F Q (B ⊗ 1))` on first-wire matrices. -/
def middleTrace (F Q : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) : Matrix Y₁ Y₁ ℂ →ₗ[ℂ] ℂ where
  toFun B := (F * Q * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace
  map_add' B B' := by rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add]
  map_smul' a B := by
    rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- The middle trace is the trace of `F Q (B ⊗ₖ 1)`. -/
theorem middleTrace_apply (F Q : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (B : Matrix Y₁ Y₁ ℂ) :
    middleTrace F Q B = (F * Q * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace := rfl

/-- **The head traces of passed slices are the middle traces of the passage blocks**:
`tr(F R_h) = Σ_l tr(F Q_l (S_(l h) ⊗ 1))`. -/
theorem trace_head_passed (R : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (S : H → H → Matrix Y₁ Y₁ ℂ) (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    (F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (h : H) :
    (F * R h).trace = ∑ l, middleTrace F (Q l) (S l h) := by
  rw [hR h, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [middleTrace_apply, Matrix.mul_assoc]

/-- **The row moment of the head traces from the middle, through the passage** (Lemma 15.17). -/
theorem rowMoment_of_middle (R : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (S : H → H → Matrix Y₁ Y₁ ℂ) (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    (F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (U : Matrix H H ℂ) (k : ℂ)
    (hS : ∀ j h, ∑ l, U l h • S j l = ∑ l, U j l • S l h)
    (hmid : ∀ l B, ∑ j, U j l * (F * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      k * (F * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace) (h : H) :
    ∑ g, U g h * (F * R g).trace = k * (F * R h).trace := by
  simp only [trace_head_passed R Q S hR F]
  exact close_through_passage (fun l => middleTrace F (Q l)) S U k (fun l B => hmid l B) hS h

/-- **The closure of the head traces by the columns from the middle** (Lemma 15.17): for slices passed through the
first letter, `U = g gᴴ` commuting with the passage and closing the middle, a self-adjoint head, self-adjoint columns
under it and `k` real. -/
theorem closure_of_middle {I : Type} [Fintype I] (R : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (Q : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (S : H → H → Matrix Y₁ Y₁ ℂ)
    (hR : ∀ h, R h = ∑ l, Q l * (S l h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) (F : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (g : Matrix H I ℂ) {k : ℂ} (hkr : star k = k) (hF : Fᴴ = F)
    (hherm : ∀ i, (colAct R g i)ᴴ = colAct R g i) (hunder : ∀ i, colAct R g i * F = colAct R g i)
    (hS : ∀ j h, ∑ l, (g * gᴴ) l h • S j l = ∑ l, (g * gᴴ) j l • S l h)
    (hmid : ∀ l B, ∑ j, (g * gᴴ) j l * (F * Q j * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace =
      k * (F * Q l * (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))).trace) :
    ∀ h, ∑ i, g h i * (colAct R g i).trace = k * ((R h)ᴴ * F).trace :=
  closure_of_rowMoment g hkr hF hherm hunder (rowMoment_of_middle R Q S hR F (g * gᴴ) k hS hmid)

end SymPlGH.Evaluation.Odd.Codes
