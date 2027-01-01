module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindParts

/-!
# Graded and paired units on the sector-blind matrix part

See Lemma 17.27.

An operator on the matrix parts times a matrix `E` on the bits acts on the bit blocks through its matrix part and `E`
(`bitBlk_krW_mul`, `bitBlk_mul_krW`). Units on the matrix parts with gradings `Γo`, `Γi` on the output and input bits
(`Γo` an involution) that intertwine a matrix and keep the twists intertwine its sector-blind matrix part up to the
degree of homogeneity of the bit matrix of the twist (`Γo * B τ * Γi = e τ • B τ`, `blindPart_comm_grade`). Two units
on the matrix parts acting alike on the output of a matrix act alike on its sector-blind matrix part
(`blindPart_out_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Ordinary.TypedRecord
open Matrix
open scoped Matrix Kronecker BigOperators

section Grade

variable {𝕜 : Type} [Field 𝕜] {n : ℕ} {dim dim₀ μ : Fin n → ℕ} (sp : ∀ x, Fin (dim x) ≃ Fin (dim₀ x) × Fin (μ x))
  {u v : List (Fin n)}

/-- **Two units on the matrix parts acting alike on the output of a matrix act alike on its sector-blind matrix part**
when they keep the twists of the pairs they move. -/
theorem blindPart_out_eq (B : Fin 2 → Matrix (WordIdx μ v) (WordIdx μ u) 𝕜)
    (τOf : WordIdx dim₀ v → WordIdx dim₀ u → Fin 2) (X : Matrix (WordIdx dim v) (WordIdx dim u) 𝕜)
    (D₁ D₂ : Matrix (WordIdx dim₀ v) (WordIdx dim₀ v) 𝕜) (hX : krW sp D₁ 1 * X = krW sp D₂ 1 * X)
    (hL₁ : ∀ j j' i, D₁ j j' ≠ 0 → τOf j' i = τOf j i) (hL₂ : ∀ j j' i, D₂ j j' ≠ 0 → τOf j' i = τOf j i) :
    D₁ * blindPart sp B τOf X = D₂ * blindPart sp B τOf X := by
  have eL : ∀ D : Matrix (WordIdx dim₀ v) (WordIdx dim₀ v) 𝕜, (∀ j j' i, D j j' ≠ 0 → τOf j' i = τOf j i) →
      ∀ j i, (D * blindPart sp B τOf X) j i = bitCoef (B (τOf j i)) (bitBlk sp (krW sp D 1 * X) j i) := by
    intro D hL j i
    rw [bitBlk_krW_one_mul, bitCoef_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j' _ => ?_
    by_cases hD : D j j' = 0
    · simp [hD, bitCoef_zero]
    · rw [bitCoef_smul, blindPart, hL j j' i hD]
  ext j i
  rw [eL D₁ hL₁, eL D₂ hL₂, hX]

end Grade

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
