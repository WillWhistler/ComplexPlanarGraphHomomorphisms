module

public import SymPlGH.Evaluation.Odd.Record.SortedCopyConstMerge

/-!
# The partial merge of compressed copies as a pin-compressed cable (Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

* `sortedCopy_eq_pinCompress`: **the partial merge at `cB` of the copies `(A ⊗ 1) O' (1 ⊗ A)` is the compression of a
  cable `M` by `1 ⊗ (((pin ⊗ 1) Dm) ⊗ 1)`** when the merged family `Σ m A mᴴ` is `1 ⊗ (Dm ⊗ 1)` with `Dm`
  self-adjoint, the pin is an isometry and `M` carries every pinned merge `(1 ⊗ ((pin ⊗ 1) ⊗ 1)) m_(cD)` of the pairs
  outside `P` to `O'` (`sortedCopy_compress_merge`, `pinCompress_merge`, `kron_sandwich_compress`). This is the shape
  of the premise `hId` of the rule of the partial merge with the pin-summed comparison sub-codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y Xh : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y] [Fintype Xh]
  [DecidableEq Xh]

/-- **The partial merge of compressed copies is a pin-compressed cable.** -/
theorem sortedCopy_eq_pinCompress {Tw : Type} [Fintype Tw] [DecidableEq Tw]
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (A : (J → PositionPair F O) → Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ)
    (O' : Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ) (cB : {a // P a} → PositionPair F O)
    (hOld : ∀ cD, Old (sortedJoin F O P cB cD) =
      (A (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ A (sortedJoin F O P cB cD)))
    (Dm : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)
    (hDs : Dmᴴ = Dm)
    (hD : ∑ cD, sortedTailMerge F O P W Y cD * A (sortedJoin F O P cB cD) * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (Dm ⊗ₖ (1 : Matrix Y Y ℂ)))
    (pin : Matrix Tw ({a // ¬ P a} → F.X false × F.X true) ℂ) (hpiso : pinᴴ * pin = 1)
    (M : Matrix ((Fin O.k × ((Tw × W) × Y)) × Xh) (Xh × (Fin O.k × ((Tw × W) × Y))) ℂ)
    (hN : ∀ cD, M * ((1 : Matrix Xh Xh ℂ) ⊗ₖ (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
        ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) * sortedTailMerge F O P W Y cD)) =
      ((((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        sortedTailMerge F O P W Y cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O') :
    sortedCopy F O P Old cB =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ (((pin ⊗ₖ (1 : Matrix W W ℂ)) * Dm) ⊗ₖ (1 : Matrix Y Y ℂ)))ᴴ ⊗ₖ
          (1 : Matrix Xh Xh ℂ)) * M *
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ
          (((pin ⊗ₖ (1 : Matrix W W ℂ)) * Dm) ⊗ₖ (1 : Matrix Y Y ℂ)))) := by
  have hV : ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
      (1 : Matrix Y Y ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hpiso, Matrix.one_mul, Matrix.one_mul, one_kronecker_one, one_kronecker_one]
  have hnat := fun cD => pinCompress_merge ((pin ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) hV M
    (sortedTailMerge F O P W Y cD) O' (hN cD)
  have hDs' : (Dm ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = Dm ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, hDs]
  rw [sortedCopy_compress_merge F O P Old A O' cB hOld _ hD _ hnat,
    kron_sandwich_compress _ _ hDs' M, kron_one_mul_kron_one]

end SymPlGH.Evaluation.Odd.Codes
