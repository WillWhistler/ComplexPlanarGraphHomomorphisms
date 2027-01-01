module

public import SymPlGH.Evaluation.Odd.Record.Slot.SlotSelectorSplit

/-!
# The forward comparison carried to the other shore (Lemma 15.17)

See Lemma 15.17.

A forward comparison in pair-0 coordinates carries to the conjugated slices of the other shore (`forward_at_shore`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
open Matrix SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
open scoped Kronecker
namespace SymPlGH.Evaluation.Odd.Record

/-- A forward comparison in pair-0 coordinates carries to the conjugated slices of the other shore: when the plain sum
of `S z m ⊗ M z` is a combination of the projections `p₀ c`, the reindexed sum intertwines the reindexed unitary with
the combination of the split place slices. -/
theorem forward_at_shore {J Z Y W Y' W' : Type} [Fintype J] [Fintype Z]
    [Fintype Y] [Fintype W] [DecidableEq Y] [DecidableEq W] [Fintype Y'] [Fintype W']
    (e : (Y' × W') ≃ (Y × W)) (a : Y' → Y) (b : W' → W)
    (he : ∀ i j, e (i,j) = (a i,b j))
    (S : Z → Z → Matrix Y Y ℂ) (M : Z → Matrix W W ℂ)
    (S' : Z → Z → Matrix Y' Y' ℂ) (M' : Z → Matrix W' W' ℂ)
    (P : Matrix (Y × W) (Y × W) ℂ) (U : Matrix (Y' × W') (Y' × W') ℂ)
    (p : Matrix (Y × W) (J × (Y × W)) ℂ) (p₀ : J → Matrix (Y × W) (Y × W) ℂ)
    (f : Matrix J Z ℂ)
    (hS : ∀ z m, S' z m = (S z m).submatrix a a) (hM : ∀ z, M' z = (M z).submatrix b b)
    (hU : U = P.submatrix e e) (hP : P * Pᴴ = 1)
    (hp : ∀ c, placeSlice p c = Pᴴ * p₀ c * P)
    (hplain : ∀ m, ∑ z, S z m ⊗ₖ M z = ∑ c, f c m • p₀ c) (m : Z) :
    (∑ z, S' z m ⊗ₖ M' z) * U =
      U * (∑ c, f c m • placeSlice (CentreSelector.splitPlace p e) c) := by
  have hL : (∑ z, S' z m ⊗ₖ M' z) = (∑ z, S z m ⊗ₖ M z).submatrix e e := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, hS, hM, he, Matrix.kroneckerMap_apply]
  have hR : (∑ c, f c m • placeSlice (CentreSelector.splitPlace p e) c) =
      (∑ c, f c m • placeSlice p c).submatrix e e := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.smul_apply, CentreSelector.splitPlace_slice]
  rw [hL, hR, hU, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hplain]
  refine congrArg (fun A => Matrix.submatrix A e e) ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, hp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Record
