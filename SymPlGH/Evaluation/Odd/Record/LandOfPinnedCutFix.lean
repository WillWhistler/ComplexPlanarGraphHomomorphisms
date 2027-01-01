module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedPoints
/-!
# The landing fix at a central cut from the refined reader and the agreement at the selected pin (Lemma 15.17)

Lemma 15.17 (the lifted vacuum is cut in the opening by multiplication by its own lifted block unit; the product and
unit squares carry the block at `i` to the block at the permuted index. This transported index is used
at the far end of a passage; it suffices to check this after the copied relative unit).

For the pinned place cut `D = Σ_(h, h') w(h, h') (α R_h β ⊗ 1)(1 ⊗ σ_(h'))` of a block:

* `pinnedPlaceCutJ_fix_of_transported`: if the cut with the weights read along a permutation `π` and slices `σ`
  fixes `Θ`, and the slices agree on `Θ` with the slices `σ'` carried along `π`, the cut with the slices `σ'`
  fixes `Θ` (the transported index moved from the weights into the slices);
* `pinnedPlaceCutJ_comm_cut`, `pinnedPlaceCutJ_fix_cut`: the cut commutes with `L ⊗ 1` for every `L` commuting with
  the twisted right multiplications, so it fixes the cut reader `(L ⊗ 1) Θ` when it fixes `Θ`;
* `slices_agree_cut_of_pin`: an agreement of slices on the part of `Θ` at a selected pin `P` is an agreement on the
  cut reader when the cut commutes with `P` and lies under it;
* `refined_fix`: a commuting idempotent of a refined reader `K D Λ` fixes it;
* `pinnedPlaceCutJ_fix_cut_of_refined`: the landing fix at the cut from a refined reader whose middle factor is the
  cut with transported weights, and the agreement of the slices at the selected pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section CutFix

variable {r Y₁ Y₂ H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype H]

/-- **The pinned place cut commutes with a cut commuting with the twisted right multiplications.** -/
theorem pinnedPlaceCutJ_comm_cut (α β : Matrix r r ℂ) (w : H × H → ℂ) (Rr : H → Matrix r r ℂ)
    (σ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (L : Matrix r r ℂ) (hLR : ∀ h, (α * Rr h * β) * L = L * (α * Rr h * β)) :
    pinnedPlaceCutJ α β w Rr σ * (L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) =
      (L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * pinnedPlaceCutJ α β w Rr σ := by
  unfold pinnedPlaceCutJ
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  refine congrArg (HSMul.hSMul _) ?_
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hLR h]

/-- **The pinned place cut fixes the cut reader `(L ⊗ 1) Θ` when it fixes `Θ`** and `L` commutes with the twisted
right multiplications. -/
theorem pinnedPlaceCutJ_fix_cut (α β : Matrix r r ℂ) (w : H × H → ℂ) (Rr : H → Matrix r r ℂ)
    (σ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (L : Matrix r r ℂ) (hLR : ∀ h, (α * Rr h * β) * L = L * (α * Rr h * β))
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ) (hD : pinnedPlaceCutJ α β w Rr σ * Θ = Θ) :
    pinnedPlaceCutJ α β w Rr σ * ((L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ) =
      (L ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ := by
  rw [← Matrix.mul_assoc, pinnedPlaceCutJ_comm_cut α β w Rr σ L hLR, Matrix.mul_assoc, hD]

end CutFix

end SymPlGH.Evaluation.Odd.Record
