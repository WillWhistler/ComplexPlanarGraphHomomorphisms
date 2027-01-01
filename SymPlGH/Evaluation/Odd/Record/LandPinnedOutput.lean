module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedRange

/-!
# Landing from the factored output pins (Lemma 15.17)

Lemma 15.17.

The register coefficient of the pinned operator is `F_t R_h`, and its column is an output projection of the slice:
`(c Q(k, t)) U = U P_t σ_k`. In that order the pinned operator on the copy `(L ⊗ U) Θ` factors as the old head cut
`Σ_t (F'_t L) ⊗ (U P_t)` applied after the pinned place cut `Σ_(h, k) w(h, k) (R'_h ⊗ σ_k)`
(`pinned_output_factor`). Both fix the reader, so the operator lands (`land_output`), on the pair of letters
(`land_of_pinnedCopyJ_output`) and on the first letter (`land_of_pinnedCopy_output`). No commutation of the pins with
the right multiplications and no transport of the points is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Output

variable {r T H W Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype T] [Fintype H]
  [Fintype W] [DecidableEq W] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The pinned operator on a copy factors through the output pins** (Lemma 15.17): with the column an output
projection of the slice, `(c Q(k, t)) U = U P_t σ_k`, and `L` commuting with the twisted right multiplications. -/
theorem pinned_output_factor (c : ℂ) (α β : Matrix r r ℂ) (hβα : β * α = 1) (F : T → Matrix r r ℂ)
    (w : H × H → ℂ) (R : H → Matrix r r ℂ) (Q : H → T → Matrix W W ℂ)
    (L : Matrix r r ℂ) (U : Matrix W W ℂ) (σ : H → Matrix W W ℂ) (P : T → Matrix W W ℂ)
    (hLR : ∀ h, (α * R h * β) * L = L * (α * R h * β))
    (hcol : ∀ t k, (c • Q k t) * U = U * P t * σ k) :
    (c • ∑ j : (Σ _ : H × H, T), (α * (F j.2 * (w j.1 • R j.1.1)) * β) ⊗ₖ Q j.1.2 j.2) *
       (L ⊗ₖ U) =
    (∑ t, ((α * F t * β) * L) ⊗ₖ (U * P t)) *
       (∑ h, ∑ k, w (h,k) • ((α * R h * β) ⊗ₖ σ k)) := by
  have aux (t : T) (h : H) :
      (α * F t * β * L) * (α * R h * β) = α * (F t * R h) * β * L := by
    rw [Matrix.mul_assoc _ L, ← hLR, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc β α, hβα, Matrix.one_mul]
  rw [Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, aux]
  rw [smul_comm c, ← Matrix.kronecker_smul, ← Matrix.smul_mul, hcol]

/-- **The pinned operator lands on the copy of a reader from the output pins** (Lemma 15.17): the old head
cut fixes the reader at every pin, the pinned place cut fixes it, and the twisted pins sum to `1`. -/
theorem land_output (c : ℂ) (α β : Matrix r r ℂ) (hβα : β * α = 1) (F : T → Matrix r r ℂ)
    (w : H × H → ℂ) (R : H → Matrix r r ℂ) (Q : H → T → Matrix W W ℂ)
    (L : Matrix r r ℂ) (U : Matrix W W ℂ) (σ : H → Matrix W W ℂ) (Θ : Matrix (r × W) (r × W) ℂ)
    (hpart : ∑ t, α * F t * β = 1)
    (hblk : ∀ t, ∃ P : Matrix W W ℂ,
       ((α * F t * β * L) ⊗ₖ P) * Θ = ((α * F t * β * L) ⊗ₖ (1 : Matrix W W ℂ)) * Θ ∧
       ∀ k, (c • Q k t) * U = U * P * σ k)
    (hLR : ∀ h, (α * R h * β) * L = L * (α * R h * β))
    (hD : (∑ h, ∑ k, w (h,k) • ((α * R h * β) ⊗ₖ σ k)) * Θ = Θ) :
    (c • ∑ j : (Σ _ : H × H, T), (α * (F j.2 * (w j.1 • R j.1.1)) * β) ⊗ₖ Q j.1.2 j.2) *
      ((L ⊗ₖ U) * Θ) = (L ⊗ₖ U) * Θ := by
  choose P hp hc using hblk
  rw [← Matrix.mul_assoc, pinned_output_factor c α β hβα F w R Q L U σ P hLR hc,
    Matrix.mul_assoc, hD, Matrix.sum_mul]
  have e (t : T) : ((α * F t * β * L) ⊗ₖ (U * P t)) * Θ = ((α * F t * β * L) ⊗ₖ U) * Θ := by
    have g := congrArg (((1 : Matrix r r ℂ) ⊗ₖ U) * ·) (hp t)
    simpa only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using g
  simp only [e]
  rw [← Matrix.sum_mul]
  have g : (∑ t, α * F t * β * L) = L := by rw [← Matrix.sum_mul, hpart, Matrix.one_mul]
  refine congrArg (· * _) ?_
  ext i j
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.sum_mul]
  exact congrArg (· * U i.2 j.2) ((Matrix.sum_apply _ _ _ _).symm.trans (congrFun (congrFun g i.1) j.1))

end Output

section OutputLetters

variable {r T H Y₁ Y₂ : Type} [Fintype r] [DecidableEq r] [Fintype T] [Fintype H]
  [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **A pinned operator on the pair of letters lands from the output pins** (Lemma 15.17). -/
theorem land_of_pinnedCopyJ_output (c : ℂ) (α β : Matrix r r ℂ) (hβα : β * α = 1) (F : T → Matrix r r ℂ)
    (w : H × H → ℂ) (Rr : H → Matrix r r ℂ) (Q : H → T → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (L : Matrix r r ℂ) (A : Matrix Y₁ Y₁ ℂ) (B : Matrix Y₂ Y₂ ℂ)
    (σ : H → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ)
    (hpart : ∑ t, α * F t * β = 1)
    (hblk : ∀ t, ∃ P : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ,
       ((α * F t * β * L) ⊗ₖ P) * Θ = ((α * F t * β * L) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ ∧
       ∀ k, (c • Q k t) * (A ⊗ₖ B) = (A ⊗ₖ B) * P * σ k)
    (hLR : ∀ h, (α * Rr h * β) * L = L * (α * Rr h * β))
    (hD : pinnedPlaceCutJ α β w Rr σ * Θ = Θ) :
    (c • ∑ j : (Σ _ : H × H, T), (α * (F j.2 * (w j.1 • Rr j.1.1)) * β) ⊗ₖ Q j.1.2 j.2) *
      ((L ⊗ₖ (A ⊗ₖ B)) * Θ) = (L ⊗ₖ (A ⊗ₖ B)) * Θ := by
  refine land_output c α β hβα F w Rr Q L (A ⊗ₖ B) σ Θ hpart hblk hLR ?_
  simpa only [pinnedPlaceCutJ, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using hD

/-- **A pinned operator on the first letter lands from the output pins** (Lemma 15.17). -/
theorem land_of_pinnedCopy_output (c : ℂ) (α β : Matrix r r ℂ) (hβα : β * α = 1) (F : T → Matrix r r ℂ)
    (w : H × H → ℂ) (Rr : H → Matrix r r ℂ) (Q : H → T → Matrix Y₁ Y₁ ℂ) (L : Matrix r r ℂ)
    (A : Matrix Y₁ Y₁ ℂ) (B : Matrix Y₂ Y₂ ℂ) (σ : H → Matrix Y₁ Y₁ ℂ)
    (Θ : Matrix (r × (Y₁ × Y₂)) (r × (Y₁ × Y₂)) ℂ)
    (hpart : ∑ t, α * F t * β = 1)
    (hblk : ∀ t, ∃ P : Matrix Y₁ Y₁ ℂ,
       ((α * F t * β * L) ⊗ₖ (P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * Θ =
         ((α * F t * β * L) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ ∧
       ∀ k, A * P * σ k = (c • Q k t) * A)
    (hLR : ∀ h, (α * Rr h * β) * L = L * (α * Rr h * β))
    (hD : pinnedPlaceCut (Y₂ := Y₂) α β w Rr σ * Θ = Θ) :
    leftExtOp Y₂ (c • ∑ j : (Σ _ : H × H, T), (α * (F j.2 * (w j.1 • Rr j.1.1)) * β) ⊗ₖ Q j.1.2 j.2) *
      ((L ⊗ₖ (A ⊗ₖ B)) * Θ) = (L ⊗ₖ (A ⊗ₖ B)) * Θ := by
  have h : ∀ t, ∃ P : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ,
       ((α * F t * β * L) ⊗ₖ P) * Θ = ((α * F t * β * L) ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) * Θ ∧
       ∀ k, (c • (Q k t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) * (A ⊗ₖ B) =
          (A ⊗ₖ B) * P * (σ k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) := by
    intro t
    obtain ⟨P,hP,hc⟩ := hblk t
    refine ⟨P ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ), hP, fun k => ?_⟩
    rw [← Matrix.smul_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hc]
  have hJ := land_of_pinnedCopyJ_output c α β hβα F w Rr (fun k t => Q k t ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))
    L A B (fun k => σ k ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) Θ hpart h hLR hD
  refine Eq.trans ?_ hJ
  congr 1
  ext p q
  simp only [leftExtOp, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

end OutputLetters

end SymPlGH.Evaluation.Odd.Record
