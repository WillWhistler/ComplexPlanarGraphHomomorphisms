module

public import SymPlGH.Problem.TwoSorted.TwoSortedGradedProductOneTable
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductForwardFiniteQuery

/-!
# View the finite product palette as an ungauged frame

With unit gauges and unchanged periods, framing keeps the exact
product tables and their finite label order. The packaged equality
also retains the dependent grade certificate of every label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open scoped Classical

variable {l r : ℕ} {P : Presentation l r}

private def pack (R : ResiduePalette P) (block : Fin l → Fin r → P.field.K)
    (left : Fin R.leftOrder → Finset (Fin l → P.field.K))
    (right : Fin R.rightOrder → Finset (Fin r → P.field.K)) :
    Σ Q : Presentation l r, ResiduePalette Q :=
  ⟨⟨P.field,block,framedTableFieldList left,framedTableFieldList right⟩,
    ⟨R.leftOrder,R.rightOrder,R.leftPositive,R.rightPositive,
      fun i => (framedTableFieldGrade left i).val,fun i => (framedTableFieldGrade right i).val,
      fun i => (framedTableFieldGrade left i).isLt,fun i => (framedTableFieldGrade right i).isLt⟩⟩

end SymPlGH.TwoSorted.FramedProductData
