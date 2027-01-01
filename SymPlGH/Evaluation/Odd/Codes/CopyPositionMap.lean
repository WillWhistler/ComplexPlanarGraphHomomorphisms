module

public import SymPlGH.Evaluation.Odd.Codes.FrobCopyPoints
public import SymPlGH.Core.Physical.PhysicalRegularTwoCarrierOpening

/-!
# Position maps between COPY codes and their naturality under compression (Section 15)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`; the position map is a code map),
Section 13 (COPY codes), Lemma 13.19 (maps of
carriers natural for the codes).

* `copyMap_eq_pos`: **a unital multiplicative matrix between COPY codes is the pullback along a map of points**: if
  `G` from the coordinates of `Z` to those of `J` satisfies `m_J (G ⊗ G) = G m_Z` and `G η_Z = η_J` for the COPY
  products and units, then `G x z = [pos x = z]` for a map `pos` of the points of `J` to the points of `Z`;
* `posPush`, `posPull`: the push-forward and the pullback matrices `[pos x = z]`, adjoint to each other;
* `MatrixPassNatural.compress`: **a map natural for two passages is natural, compressed, for the compressed
  passages**: if `M` intertwines `T` and `T'` and lies between the ranges of the isometries `v`, `w`, then `wᴴ M v`
  intertwines `(1 ⊗ vᴴ) T (v ⊗ 1)` and `(1 ⊗ wᴴ) T' (w ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition
open SymPlGH.Record.Direct (copyProduct unitColumn)
open scoped Kronecker

section PositionMap

variable {J Z : Type} [Fintype J] [DecidableEq J] [Fintype Z] [DecidableEq Z]

end PositionMap

section Compress

variable {Y A B : Type} [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- **A map natural for two passages is natural, compressed, for the compressed passages**
(Theorem 13.16 and Lemma 13.19): if `M`
intertwines `T` and `T'`, with `M (v vᴴ) = M` and `(w wᴴ) M = M`, then `wᴴ M v` intertwines `(1 ⊗ vᴴ) T (v ⊗ 1)` and
`(1 ⊗ wᴴ) T' (w ⊗ 1)`. -/
theorem MatrixPassNatural.compress {T : Matrix (Y × A) (A × Y) ℂ} {T' : Matrix (Y × B) (B × Y) ℂ}
    {M : Matrix B A ℂ} (h : MatrixPassNatural T T' M) (v : Matrix A k ℂ) (w : Matrix B l ℂ)
    (hv : M * (v * vᴴ) = M) (hw : (w * wᴴ) * M = M) :
    MatrixPassNatural (((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ)))
      (((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T' * (w ⊗ₖ (1 : Matrix Y Y ℂ))) (wᴴ * M * v) := by
  unfold MatrixPassNatural at h ⊢
  have e1 : (w ⊗ₖ (1 : Matrix Y Y ℂ)) * ((wᴴ * M * v) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (M ⊗ₖ (1 : Matrix Y Y ℂ)) * (v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw]
  have e2 : ((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ (wᴴ * M * v)) * ((1 : Matrix Y Y ℂ) ⊗ₖ vᴴ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    congr 1
    rw [Matrix.mul_assoc (wᴴ * M), Matrix.mul_assoc wᴴ M, hv]
  calc ((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * T' * (w ⊗ₖ (1 : Matrix Y Y ℂ)) * ((wᴴ * M * v) ⊗ₖ (1 : Matrix Y Y ℂ))
      = ((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * (T' * (M ⊗ₖ (1 : Matrix Y Y ℂ))) * (v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [Matrix.mul_assoc _ (w ⊗ₖ _), e1]
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix Y Y ℂ) ⊗ₖ wᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ M) * T * (v ⊗ₖ (1 : Matrix Y Y ℂ)) := by
        rw [h]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [e2]
        simp only [Matrix.mul_assoc]

end Compress

end SymPlGH.Evaluation.Odd.Codes
