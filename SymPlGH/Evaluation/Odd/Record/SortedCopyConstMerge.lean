module

public import SymPlGH.Evaluation.Odd.Record.SortedCopyMul
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotUniformMerge
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedMerges
/-!
# The partial merge of constant copies, and the compression by an explicit merged family (Section 15)

See Section 15.

* `sortedCopy_const_of_merge`: **the partial merge of the constant copies `O'` is any cable `Old'` that carries each
  merge of the pairs outside `P` to `O'`**, `Old' (1 ⊗ m_(cD)) = (m_(cD) ⊗ 1) O'` (the ranges of the merges sum to
  the identity, `sortedTailMerge_sum`);
* `sortedCopy_compress_of_sum`: when the copies at `(cB, cD)` are one cable `O'` compressed on both sides by `A`, the
  partial merge is the partial merge of the constant copies compressed by `1 ⊗ D₀`, for any `D₀` with
  `Σ_(cD) m_(cD) A m_(cD)ᴴ = 1 ⊗ D₀`;
* `sortedCopy_compress_merge`: the two together, `sortedCopy Old cB = ((1 ⊗ D₀) ⊗ 1) Old' (1 ⊗ (1 ⊗ D₀))`;
* `pinCompress_merge`: the compression of a cable by an isometric pin carries the merges when the cable carries
  the pinned merges;
* `kron_sandwich_compress`: a self-adjoint `D` after the compression of a cable by `1 ⊗ V` is the compression by
  `1 ⊗ V D`.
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

/-- **The partial merge of constant copies is a cable carrying every merge of the pairs outside `P` to the copy.** -/
theorem sortedCopy_const_of_merge
    (O' : Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (Old' : Matrix ((Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)) × Xh)
      (Xh × (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y))) ℂ)
    (cB : {a // P a} → PositionPair F O)
    (hnat : ∀ cD, Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) =
      (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O') :
    sortedCopy F O P (fun _ => O') cB = Old' := by
  unfold sortedCopy
  have term : ∀ cD, (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O' *
      ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ =
      Old' * (((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) *
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ) := by
    intro cD
    rw [← hnat cD, Matrix.mul_assoc]
  rw [Finset.sum_congr rfl fun cD _ => term cD, ← Matrix.mul_sum]
  have hs : ∑ cD : {a // ¬ P a} → PositionPair F O, ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) *
      ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [one_kron_mergeSum, sortedTailMerge_sum, one_kronecker_one]
  rw [hs, Matrix.mul_one]

/-- **The partial merge of copies compressed on both sides by a family**, for any `D₀` presenting the merged family. -/
theorem sortedCopy_compress_of_sum
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (A : (J → PositionPair F O) → Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ)
    (O' : Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ) (cB : {a // P a} → PositionPair F O)
    (hOld : ∀ cD, Old (sortedJoin F O P cB cD) =
      (A (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ A (sortedJoin F O P cB cD)))
    (D₀ : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
        ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ)
    (hD : ∑ cD, sortedTailMerge F O P W Y cD * A (sortedJoin F O P cB cD) * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀) :
    sortedCopy F O P Old cB =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * sortedCopy F O P (fun _ => O') cB *
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀)) := by
  have e1 : sortedCopy F O P Old cB = sortedCopy F O P
      (fun c => (A c ⊗ₖ (1 : Matrix Xh Xh ℂ)) * (fun _ => O') c * ((1 : Matrix Xh Xh ℂ) ⊗ₖ A c)) cB := by
    unfold sortedCopy
    exact Finset.sum_congr rfl fun cD _ => by rw [hOld cD]
  rw [e1]
  refine (sortedCopy_mul F O P (fun c => A c ⊗ₖ (1 : Matrix Xh Xh ℂ)) (fun _ => O')
    (fun c => (1 : Matrix Xh Xh ℂ) ⊗ₖ A c) cB).trans ?_
  have l : ∑ cD, (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) *
      (A (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ))ᴴ =
      ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀) ⊗ₖ (1 : Matrix Xh Xh ℂ) := by
    rw [← hD]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    ext ⟨a, x⟩ ⟨b, x'⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have r : ∑ cD, ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) *
      ((1 : Matrix Xh Xh ℂ) ⊗ₖ A (sortedJoin F O P cB cD)) * ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix Xh Xh ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀) := by
    rw [← hD]
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    ext ⟨x, a⟩ ⟨x', b⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [l, r]

/-- **The partial merge of compressed copies through a cable carrying the merges to the constant copy**:
`sortedCopy Old cB = ((1 ⊗ D₀) ⊗ 1) Old' (1 ⊗ (1 ⊗ D₀))`. -/
theorem sortedCopy_compress_merge
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (A : (J → PositionPair F O) → Matrix (Fin O.k × (W × Y)) (Fin O.k × (W × Y)) ℂ)
    (O' : Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ) (cB : {a // P a} → PositionPair F O)
    (hOld : ∀ cD, Old (sortedJoin F O P cB cD) =
      (A (sortedJoin F O P cB cD) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ A (sortedJoin F O P cB cD)))
    (D₀ : Matrix ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)
        ((({a // ¬ P a} → F.X false × F.X true) × W) × Y) ℂ)
    (hD : ∑ cD, sortedTailMerge F O P W Y cD * A (sortedJoin F O P cB cD) * (sortedTailMerge F O P W Y cD)ᴴ =
      (1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀)
    (Old' : Matrix ((Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y)) × Xh)
      (Xh × (Fin O.k × ((({a // ¬ P a} → F.X false × F.X true) × W) × Y))) ℂ)
    (hnat : ∀ cD, Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ sortedTailMerge F O P W Y cD) =
      (sortedTailMerge F O P W Y cD ⊗ₖ (1 : Matrix Xh Xh ℂ)) * O') :
    sortedCopy F O P Old cB =
      (((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old' *
        ((1 : Matrix Xh Xh ℂ) ⊗ₖ ((1 : Matrix (Fin O.k) (Fin O.k) ℂ) ⊗ₖ D₀)) := by
  rw [sortedCopy_compress_of_sum F O P Old A O' cB hOld D₀ hD, sortedCopy_const_of_merge F O P O' Old' cB hnat]

/-- **A self-adjoint matrix after a compression by `1 ⊗ V` is the compression by `1 ⊗ V D`.** -/
theorem kron_sandwich_compress {R L Z Z' : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] (V : Matrix Z' Z ℂ) (D : Matrix Z Z ℂ)
    (hD : Dᴴ = D) (M : Matrix ((R × Z') × L) (L × (R × Z')) ℂ) :
    (((1 : Matrix R R ℂ) ⊗ₖ D) ⊗ₖ (1 : Matrix L L ℂ)) *
        ((((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) * M * ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ V))) *
        ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ D)) =
      ((((1 : Matrix R R ℂ) ⊗ₖ (V * D))ᴴ ⊗ₖ (1 : Matrix L L ℂ)) * M *
        ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ (V * D)))) := by
  have l : (((1 : Matrix R R ℂ) ⊗ₖ D) ⊗ₖ (1 : Matrix L L ℂ)) * (((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) =
      ((1 : Matrix R R ℂ) ⊗ₖ (V * D))ᴴ ⊗ₖ (1 : Matrix L L ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_mul, hD]
  have r : ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ V)) * ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ D)) =
      (1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ (V * D)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, ← mul_kronecker_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ _ ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ D)),
    r]

/-- The compression by `(pin ⊗ 1) ⊗ 1` followed by `D ⊗ 1` is the compression by `((pin ⊗ 1) D) ⊗ 1`. -/
theorem kron_one_mul_kron_one {A B C Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] (V : Matrix A B ℂ) (D : Matrix B C ℂ) :
    (V ⊗ₖ (1 : Matrix Z Z ℂ)) * (D ⊗ₖ (1 : Matrix Z Z ℂ)) = (V * D) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  rw [← mul_kronecker_mul, Matrix.mul_one]

/-- **A cable carrying the pinned merges to a copy, compressed by the isometric pin, carries the merges**: if
`M (1 ⊗ (1 ⊗ V) m) = ((1 ⊗ V) m ⊗ 1) O'` with `Vᴴ V = 1`, the compression `((1 ⊗ V)ᴴ ⊗ 1) M (1 ⊗ (1 ⊗ V))` carries
`m` to `O'`. -/
theorem pinCompress_merge {R L Z Z' S : Type} [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L]
    [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype S] [DecidableEq S] (V : Matrix Z' Z ℂ)
    (hV : Vᴴ * V = 1) (M : Matrix ((R × Z') × L) (L × (R × Z')) ℂ) (m : Matrix (R × Z) S ℂ)
    (O' : Matrix (S × L) (L × S) ℂ)
    (h : M * ((1 : Matrix L L ℂ) ⊗ₖ (((1 : Matrix R R ℂ) ⊗ₖ V) * m)) =
      ((((1 : Matrix R R ℂ) ⊗ₖ V) * m) ⊗ₖ (1 : Matrix L L ℂ)) * O') :
    ((((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ ⊗ₖ (1 : Matrix L L ℂ)) * M * ((1 : Matrix L L ℂ) ⊗ₖ ((1 : Matrix R R ℂ) ⊗ₖ V))) *
        ((1 : Matrix L L ℂ) ⊗ₖ m) = (m ⊗ₖ (1 : Matrix L L ℂ)) * O' := by
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
    ← mul_kronecker_mul,
    Matrix.one_mul, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, hV, one_kronecker_one, Matrix.one_mul]

end SymPlGH.Evaluation.Odd.Codes
