module

public import SymPlGH.Paper.Section15PiecesLiftCrossPass
public import SymPlGH.Paper.Section15PiecesT2_1572StringChartWord

/-!
# Regrouping three word products

In the two ways of multiplying three consecutive factors, the crossings
of the last factor with the first agree. The other two crossings act on
disjoint pairs, so their sums can be interchanged.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix StrandPass
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {H U V K : Type} [Fintype H] [Fintype U] [Fintype V] [Fintype K]

/-- Changing the coordinates of the second factor in a word product. -/
theorem chart_mul_reindex (s : K ≃ U) (X : Matrix (H × U) (U × H) ℂ)
    (μ : Matrix H (H × H) ℂ) (ν : Matrix U (U × U) ℂ) :
    let σ := Equiv.prodCongr (Equiv.refl H) s
    wordMul (reindexPass s X) μ (ν.submatrix s (Equiv.prodCongr s s)) =
      (wordMul X μ ν).submatrix σ (Equiv.prodCongr σ σ) := by
  ext ⟨h,u⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact Fintype.sum_equiv s _ _ fun _ => rfl

variable [DecidableEq H] [DecidableEq U] [DecidableEq V]

set_option maxHeartbeats 500000 in
/-- Regrouping the three consecutive factors of the product. -/
theorem chart_mul_reassoc (X : Matrix (H × U) (U × H) ℂ)
    (Y : Matrix (H × V) (V × H) ℂ) (Z : Matrix (U × V) (V × U) ℂ)
    (μ : Matrix H (H × H) ℂ) (ν : Matrix U (U × U) ℂ) (η : Matrix V (V × V) ℂ) :
    let σ := (Equiv.prodAssoc H U V).symm
    wordMul (prodPass X Y) μ (wordMul Z ν η) =
      (wordMul (zPass Y Z) (wordMul X μ ν) η).submatrix σ (Equiv.prodCongr σ σ) := by
  ext ⟨h,u,v⟩ ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
  simp only [wordMul, Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_symm_apply,
    Prod.map_apply, Fintype.sum_prod_type, prodPass_apply, zPass_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [← Fintype.sum_prod_type']
  let e₀ : (U × V × H × V × U × H) ≃ V × H × U × U × H × V :=
    ⟨fun p => (p.2.2.2.1, p.2.2.2.2.2, p.2.2.2.2.1, p.1, p.2.2.1, p.2.1),
      fun q => (q.2.2.2.1, q.2.2.2.2.2, q.2.2.2.2.1, q.1, q.2.2.1, q.2.1),
      fun _ => rfl, fun _ => rfl⟩

  refine Fintype.sum_equiv e₀ (_ : _ → ℂ) _ ?_
  rintro ⟨u₀,v₀,h₀,v₁,u₁,h₁⟩
  dsimp only [e₀, Equiv.coe_fn_mk]
  ring

end SymPlGH.Paper.Section15Steps
