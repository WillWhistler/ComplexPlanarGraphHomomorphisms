module

public import SymPlGH.Paper.Section15StepsStringsAssoc
public import SymPlGH.Paper.Section15StepsLiftsPadProduct

/-!
# Section 15.11, Lemma 15.43 (8b): the padding of a concatenation, from the left

* `padConc_append_concat`: the padding `C_{T T'} : M ⊗ (𝒩 ⊗ T T') ⊗ H → (T T')⁺` after the concatenation
  `1 ⊗ ε_{T,T'} ⊗ 1` is the concatenation `((M T) T') H` of the four pieces.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.TwoSorted
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {l r : ℕ} {Pr : Presentation l r} {R : ResiduePalette Pr} {F : CodeFamily Bool} {q : ℕ}
  (K : KindCharts R F q) {N : ℕ} (sort : Fin N → Bool)

local notation "G" => F.Tup sort

/-- **The padding of a concatenation, from the left**: `C_{T T'} (1 ⊗ ε_{T,T'} ⊗ 1)` is the concatenation
`((M T) T') H` of the four pieces. -/
theorem padConc_append_concat (T T' : List Bool) :
    padConc K sort (T ++ T') *
        (((1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ) ⊗ₖ strConcat K sort T T') ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) =
      (strConcatTo K sort (true :: (T ++ T')) [false] (padded (T ++ T')) rfl *
          ((strConcatTo K sort (true :: T) T' (true :: (T ++ T')) rfl *
              (strConcatTo K sort [true] T (true :: T) rfl ⊗ₖ
                (1 : Matrix (G × strType q T') (G × strType q T') ℂ))) ⊗ₖ
            (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ))).submatrix id
        (Equiv.prodCongr
          (Equiv.prodAssoc (G × strType q [true]) (G × strType q T) (G × strType q T')).symm
          (Equiv.refl (G × strType q [false]))) := by
  have ha := strConcat_assoc K sort [true] T T' (true :: (T ++ T')) rfl rfl
  have e1 : padConc K sort (T ++ T') =
      strConcatTo K sort (true :: (T ++ T')) [false] (padded (T ++ T')) rfl *
        (strConcatTo K sort [true] (T ++ T') (true :: (T ++ T')) rfl ⊗ₖ
          (1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ)) := rfl
  rw [e1, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ha]
  ext x ⟨⟨m, ⟨t, t'⟩⟩, h⟩
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]
  rfl

end SymPlGH.Paper.Section15Steps
