module

public import SymPlGH.Paper.Section15PiecesChartStepDefs

/-!
# Passage naturality of a tensor of fixed matrices

Carry the second matrix through the first letter and compose with the first
matrix. Naturality follows at each step from the two passage intertwiners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {U H W Y : Type} [Fintype Y]

local notation "s" => successiveCablePassage

private theorem chart_fixed_assoc (c : Matrix (Y × U) (U × Y) ℂ) (P : Matrix (Y × H) (H × Y) ℂ)
    (Q : Matrix (Y × W) (W × Y) ℂ) :
    reindexMatrixPassage (Equiv.prodAssoc U H W) (s c (s P Q)) = s (s c P) Q := by
  ext ⟨i, ⟨u, h⟩, w⟩ ⟨⟨⟨v, k⟩, x⟩, j⟩
  exact congrFun (congrFun (Matrix.mul_assoc (passageBlock c u v) (passageBlock P h k)
    (passageBlock Q w x)).symm i) j

variable [DecidableEq Y] [Fintype U] [Fintype H] [DecidableEq H] [Fintype W] [DecidableEq W]

/-- The tensor product of two fixed matrices is fixed for the passage of the pair of letters. -/
theorem chart_fixed_tensor (c : Matrix (Y × U) (U × Y) ℂ)
    (P : Matrix (Y × H) (H × Y) ℂ) (Q : Matrix (Y × W) (W × Y) ℂ)
    (b : Matrix (H × U) (U × H) ℂ) (F : Matrix (U × H) (U × H) ℂ)
    (A : Matrix (U × W) (U × W) ℂ)
    (hF : MatrixPassNatural (s c P) (s c P) F)
    (hA : MatrixPassNatural (s c Q) (s c Q) A)
    (hb : MatrixPassNatural (s c P) (s P c) b)
    (hb' : MatrixPassNatural (s P c) (s c P) bᴴ) :
    MatrixPassNatural (s c (s P Q)) (s c (s P Q))
      (((F ⊗ₖ (1 : Matrix W W ℂ)) * chartStepAfter b A).submatrix
        (Equiv.prodAssoc U H W).symm (Equiv.prodAssoc U H W).symm) := by
  have hi := MatrixPassNatural.one Q
  have h := ((MatrixPassNatural.one P).kronecker hA).reindex (Equiv.prodAssoc H U W) (Equiv.prodAssoc H U W)
  rw [chart_fixed_assoc] at h
  have ht := (hF.kronecker hi).mul (((hb'.kronecker hi).mul h).mul (hb.kronecker hi))
  have he : reindexMatrixPassage (Equiv.prodAssoc U H W).symm (s (s c P) Q) = s c (s P Q) :=
    (SymPlGH.Evaluation.Odd.Codes.successiveCablePassage_assoc c P Q).symm
  rw [← he]
  exact ht.reindex (Equiv.prodAssoc U H W).symm (Equiv.prodAssoc U H W).symm

end SymPlGH.Paper.Section15Steps
