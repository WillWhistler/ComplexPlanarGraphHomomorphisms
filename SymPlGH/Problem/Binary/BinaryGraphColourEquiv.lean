module

public import SymPlGH.Problem.Actual.ActualBinaryGraphOperations

/-!
# Reindexing colour states in actual graph values
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.TwoTerminal
open scoped Classical Matrix

variable {C C' K : Type} [Fintype C] [Fintype C'] [Field K]

/-- Reindexing colours keeps the same actual graph, its drawing and
the order of the exposed vertices. -/
theorem PlanarBinaryGraphValue.reindexColours {tables : Set (Matrix C C K)}
    {A : Matrix C C K} (actual : PlanarBinaryGraphValue tables A) (index : C' ≃ C)
    (newTables : Set (Matrix C' C' K))
    (newLabel : ∀ W ∈ tables, W.submatrix index index ∈ newTables) :
    PlanarBinaryGraphValue newTables (A.submatrix index index) := by
  obtain ⟨V,E,_,_,G,plane,W,labels,c,rfl⟩ := actual
  refine ⟨V,E,inferInstance,inferInstance,G,plane,fun e => (W e).submatrix index index,
    fun e => newLabel (W e) (labels e),c,?_⟩
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  apply congrArg ((c : K) * ·)
  unfold coloredSignature
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) index.symm)
  intro f
  let renamed := Equiv.arrowCongr (Equiv.refl V) index.symm f
  have pins (v : Bool ⊕ V) :
      index (extend x y renamed v) = extend (index x) (index y) f v := by
    rcases v with i | v
    · cases i <;> rfl
    · exact index.apply_symm_apply (f v)
  change (∏ _ : V, (1 : K)) * (∏ e : E, W e (extend (index x) (index y) f (G.src e))
      (extend (index x) (index y) f (G.dst e))) =
    (∏ _ : V, (1 : K)) * (∏ e : E, (W e).submatrix index index
      (extend x y renamed (G.src e)) (extend x y renamed (G.dst e)))
  simp only [Matrix.submatrix_apply, pins]

end SymPlGH
