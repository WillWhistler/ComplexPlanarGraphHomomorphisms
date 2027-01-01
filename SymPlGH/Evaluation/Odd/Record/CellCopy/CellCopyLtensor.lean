module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyRealize
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules

/-!
# The left tensor rule read on the coordinates of a strand beside a word (Lemma 13.25)

Lemma 13.25 (the left tensor rule moves a map past the carrier of a word by the passage).

* `ltensorCoords`: the coordinates `K × (Y_w × Y_x)` of a left rule read as `(K × W) × X`;
* `ltensorMat_submatrix_coords`: **the left rule read on other coordinates is the conjugation by the passage beside
  the strand**, `(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section LtensorAlgebra

open SymPlGH.Evaluation.Odd.Fine

variable {K Wu Xu Wt Xc : Type} [Fintype K] [DecidableEq K] [Fintype Wu] [DecidableEq Wu] [Fintype Xu]
  [DecidableEq Xu] [Fintype Wt] [DecidableEq Wt] [Fintype Xc] [DecidableEq Xc]

/-- The reading of the coordinates `K × (Y_w × Y_x)` of a left rule as `(K × W) × X`. -/
def ltensorCoords (eU : Wu ≃ Wt) (l : Xu ≃ Xc) : (K × Wt) × Xc ≃ K × (Wu × Xu) :=
  (Equiv.prodAssoc K Wt Xc).trans ((Equiv.refl K).prodCongr (eU.symm.prodCongr l.symm))

/-- **The left rule read on other coordinates is the conjugation by the passage beside the strand**: if the passage
`c` past `Y_w` reads as `Π` through `eU`, and `g` reads as `G` through `l`, then `ltensorMat c g` reads as
`(Π ⊗ 1)ᴴ (1 ⊗ G) (Π ⊗ 1)`. -/
theorem ltensorMat_submatrix_coords (c : Matrix (Wu × K) (K × Wu) ℂ) (g : Matrix (K × Xu) (K × Xu) ℂ)
    (eU : Wu ≃ Wt) (l : Xu ≃ Xc) (Pi : Matrix (Wt × K) (K × Wt) ℂ) (G : Matrix (K × Xc) (K × Xc) ℂ)
    (hc : c.submatrix (eU.symm.prodCongr (Equiv.refl K)) ((Equiv.refl K).prodCongr eU.symm) = Pi)
    (hg : g.submatrix ((Equiv.refl K).prodCongr l.symm) ((Equiv.refl K).prodCongr l.symm) = G) :
    (ltensorMat c g).submatrix (ltensorCoords eU l) (ltensorCoords eU l) =
      (Codes.FrameChain.passBeside Pi Xc)ᴴ * ((1 : Matrix Wt Wt ℂ) ⊗ₖ G) * Codes.FrameChain.passBeside Pi Xc := by
  have hA : (passInMat c Xu).submatrix (eU.symm.prodCongr ((Equiv.refl K).prodCongr l.symm))
      (ltensorCoords eU l) = Codes.FrameChain.passBeside Pi Xc := by
    subst hc
    ext ⟨w, k, x⟩ ⟨⟨k', w'⟩, x'⟩
    simp [passInMat, ltensorCoords, Codes.FrameChain.passBeside, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  have hB : ((1 : Matrix Wu Wu ℂ) ⊗ₖ g).submatrix (eU.symm.prodCongr ((Equiv.refl K).prodCongr l.symm))
      (eU.symm.prodCongr ((Equiv.refl K).prodCongr l.symm)) = (1 : Matrix Wt Wt ℂ) ⊗ₖ G := by
    subst hg
    ext ⟨w, k, x⟩ ⟨w', k', x'⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  unfold ltensorMat
  rw [← Matrix.submatrix_mul_equiv _ _ _ (eU.symm.prodCongr ((Equiv.refl K).prodCongr l.symm)) _,
    ← Matrix.submatrix_mul_equiv _ _ _ (eU.symm.prodCongr ((Equiv.refl K).prodCongr l.symm)) _, hB,
    ← Matrix.conjTranspose_submatrix, hA]

end LtensorAlgebra

end SymPlGH.Evaluation.Odd.Record
