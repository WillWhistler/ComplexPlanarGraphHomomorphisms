module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy

/-!
# The place cut of the centre on the copy of a refined piece is the pinned place cut (Lemma 15.17)

Lemma 15.17 (the refined pieces `E_c D^Z_x Θ_i`).

A place cut `Σ_h R'_h ⊗ ρ_hᴴ` of an action by places, with `ρ_hᴴ = Σ_c cup(h, c) ρ_c` and the slices acting on the first
letter, `ρ_c = B_c ⊗ 1`, read along a matching of its coordinates with `r × (Y₁ × Y₂)`, is
`Σ_(h, c) cup(h, c) (R'_h ⊗ 1)(1 ⊗ (B_c ⊗ 1))`; with `R'_h = α R_h β` it is the pinned place cut
`pinnedPlaceCut α β w R σ` for the weights `w = t · cup` and the slices `σ = t⁻¹ B` (`pinnedPlaceCut_of_slices`); the
mirror on the second letter,
`ρ_c = 1 ⊗ B_c`, gives `Σ w (α R_h β ⊗ 1)(1 ⊗ (1 ⊗ σ_c))` (`pinnedPlaceCutR_form_of_slices`). Products and fixed
points are carried by the matching (`submatrix_fix_of_idem_equiv`, `submatrix_idem_equiv`,
`submatrix_comm_equiv`): the copy `K₀ D` of the refined cut `E_c D^Z_x` fixes the copy of the reader `E_c Θ`, and `D`
is idempotent with `D^Z_x`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

variable {r Y₁ Y₂ W H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype W] [DecidableEq W] [Fintype H]

/-- The reading of a sum along two matchings is the sum of the readings. -/
theorem submatrix_finsum {ι I J : Type} (s : Finset ι) (M : ι → Matrix I I ℂ) (f g : J → I) :
    (∑ i ∈ s, M i).submatrix f g = ∑ i ∈ s, (M i).submatrix f g := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.sum_apply]

/-- A Kronecker product with a sum is the sum of the Kronecker products. -/
theorem kronecker_finsum' {ι A B C E : Type} (s : Finset ι) (M : Matrix A B ℂ) (N : ι → Matrix C E ℂ) :
    M ⊗ₖ (∑ i ∈ s, N i) = ∑ i ∈ s, M ⊗ₖ N i := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The reading of a multiple is the multiple of the reading. -/
theorem smul_submatrix' {I J : Type} (c : ℂ) (M : Matrix I I ℂ) (f g : J → I) :
    (c • M).submatrix f g = c • M.submatrix f g :=
  rfl

/-- The reading of a Kronecker product along `1 × e` reads the second factor along `e`. -/
theorem kronecker_submatrix_prodCongr (e : Y₁ × Y₂ ≃ W) (A : Matrix r r ℂ) (M : Matrix W W ℂ) :
    (A ⊗ₖ M).submatrix (Equiv.prodCongr (Equiv.refl r) e) (Equiv.prodCongr (Equiv.refl r) e) =
      A ⊗ₖ M.submatrix e e := by
  ext ⟨a, y⟩ ⟨b, z⟩
  rfl

/-- The weighted pinned terms with the scale moved into the slice:
`(t c) ((R ⊗ 1)(1 ⊗ (t⁻¹ B ⊗ 1))) = c (R ⊗ (B ⊗ 1))`. -/
theorem pinned_term_scale (A : Matrix r r ℂ) (B : Matrix Y₁ Y₁ ℂ) (c t : ℂ) (ht : t ≠ 0) :
    (t * c) • ((A ⊗ₖ (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) *
      ((1 : Matrix r r ℂ) ⊗ₖ ((t⁻¹ • B) ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))) = c • (A ⊗ₖ (B ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_kronecker, Matrix.kronecker_smul,
    smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  field_simp

/-- **The place cut on the copy, left letter**: `(Σ_h R'_h ⊗ ρ_hᴴ)` read along `1 × e` is the pinned place cut. -/
theorem pinnedPlaceCut_of_slices (e : Y₁ × Y₂ ≃ W) (α β : Matrix r r ℂ) (Rr : H → Matrix r r ℂ)
    (ρ : H → Matrix W W ℂ) (B : H → Matrix Y₁ Y₁ ℂ)
    (hB : ∀ c, (ρ c).submatrix e e = B c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) (cup : H → H → ℂ)
    (hdag : ∀ h, (ρ h)ᴴ = ∑ c, cup h c • ρ c) (t : ℂ) (ht : t ≠ 0) :
    (∑ h, (α * Rr h * β) ⊗ₖ (ρ h)ᴴ).submatrix (Equiv.prodCongr (Equiv.refl r) e)
        (Equiv.prodCongr (Equiv.refl r) e) =
      pinnedPlaceCut α β (fun p => t * cup p.1 p.2) Rr (fun c => t⁻¹ • B c) := by
  unfold pinnedPlaceCut
  rw [submatrix_finsum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [kronecker_submatrix_prodCongr, hdag, submatrix_finsum, kronecker_finsum']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_submatrix', hB, Matrix.kronecker_smul, pinned_term_scale _ _ _ _ ht]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **A cut carried along a matching fixes the carried range**: if `E² = E`, the reading of `E` fixes the reading of
`E Θ`. -/
theorem submatrix_fix_of_idem_equiv (f : J ≃ I) (E Θ : Matrix I I ℂ) (hE : E * E = E) :
    E.submatrix f f * (E * Θ).submatrix f f = (E * Θ).submatrix f f := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_assoc, hE]

/-- **An idempotent carried along a matching is idempotent.** -/
theorem submatrix_idem_equiv (f : J ≃ I) (E : Matrix I I ℂ) (hE : E * E = E) :
    E.submatrix f f * E.submatrix f f = E.submatrix f f := by
  rw [Matrix.submatrix_mul_equiv, hE]

/-- **Commuting matrices carried along a matching commute.** -/
theorem submatrix_comm_equiv (f : J ≃ I) (E M : Matrix I I ℂ) (h : M * E = E * M) :
    M.submatrix f f * E.submatrix f f = E.submatrix f f * M.submatrix f f := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h]

end SymPlGH.Evaluation.Odd.Record
