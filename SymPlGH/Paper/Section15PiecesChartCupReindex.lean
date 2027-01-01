module

public import SymPlGH.Paper.Section15PiecesChartBesideCup

/-!
# Reindexing the chart beside a cup
-/

@[expose] public section
noncomputable section
namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Kronecker

/-- Regroup the two legs of the cup while retaining the outer wire. -/
def chartPairAssoc (Ω U Y : Type) : ((Ω × U) × (Y × Y)) ≃ Ω × ((U × Y) × Y) where
  toFun x := (x.1.1, ((x.1.2, x.2.1), x.2.2))
  invFun x := ((x.1, x.2.1.1), (x.2.1.2, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Adjoining an identity to the reindexed operator gives the same
operator as adjoining it before regrouping. -/
theorem chartPairAssoc_kron {Ω U Y : Type} [DecidableEq Y]
    (T : Matrix ((Ω × U) × Y) ((Ω × U) × Y) ℂ) :
    ((T.submatrix (Equiv.prodAssoc Ω U Y).symm (Equiv.prodAssoc Ω U Y).symm ⊗ₖ
      (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc Ω (U × Y) Y).symm
        (Equiv.prodAssoc Ω (U × Y) Y).symm).submatrix (chartPairAssoc Ω U Y) (chartPairAssoc Ω U Y) =
      (T ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix (Equiv.prodAssoc (Ω × U) Y Y).symm
        (Equiv.prodAssoc (Ω × U) Y Y).symm := by
  rfl

/-- Under this regrouping, the cup beside the two separate wires is
the cup beside their product. -/
theorem chartPairAssoc_cup (Ω U : Type) [DecidableEq Ω] [DecidableEq U] {Y : Type}
    (cup : Matrix (Y × Y) Unit ℂ) :
    ((1 : Matrix Ω Ω ℂ) ⊗ₖ chartBesideCup U cup).submatrix (chartPairAssoc Ω U Y)
        (Equiv.prodPUnit (Ω × U)) =
      (1 : Matrix (Ω × U) (Ω × U) ℂ) ⊗ₖ cup := by
  ext ⟨⟨a,i⟩,y,z⟩ ⟨⟨b,j⟩,⟨⟩⟩
  simp only [Matrix.submatrix_apply, chartPairAssoc, Equiv.coe_fn_mk, Equiv.prodPUnit_apply,
    Matrix.kroneckerMap_apply, chartBesideCup_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases ha : a = b <;> by_cases hi : i = j <;> simp [ha, hi]

end SymPlGH.Paper.Section15Steps
