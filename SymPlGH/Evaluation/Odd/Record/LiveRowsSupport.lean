module

public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport
public import SymPlGH.Core.FrobeniusRegularLeftAction
public import SymPlGH.Core.MixedMatrixWord

/-!
# The support of a row selection of an isometry is a relative left multiplication (Lemma 15.17)

Lemma 15.17 (only the matching corner acts).

For an isometry `E` (`Eᴴ E = 1`), a row selection `B = Sel E` with `Selᴴ Sel = D` a projection, and an element `a` of a
code whose left multiplication satisfies `E L_a = D E`, the matrix `Bᴴ B = L_a` is an orthogonal projection, it is the
support `kerProj B` (`kerProj_rows_eq`; two orthogonal projections with the same kernel agree, `orthProj_eq_of_ker`), it
carries the unit to `a` (`kerProj_rows_mulVec_unit`), and `a` is idempotent (`relCol_idem_of_rows`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.CopyPartition
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_mul mul_ofEquiv)
open scoped Kronecker ComplexOrder

/-! ### Supports of row selections -/

section Generic

variable {n : Type} [Fintype n] [DecidableEq n]

variable {I H A : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] [Fintype A]

/-- **The diagonal pin projection read through coordinates beside the pin**: the projection onto the point `p` beside
the identity, read through `1 × e`, is the indicator of the pin `p`. -/
theorem ofEquiv_pin_diag {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] (e : W ≃ Z) (p : A)
    [DecidableEq A] :
    (ofEquiv ((Equiv.refl A).prodCongr e))ᴴ * (diagonal (Pi.single p (1 : ℂ)) ⊗ₖ (1 : Matrix Z Z ℂ)) *
        ofEquiv ((Equiv.refl A).prodCongr e) =
      diagonal fun w : A × W => if w.1 = p then 1 else 0 := by
  simp only [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
  ext ⟨a, w⟩ ⟨a', w'⟩
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply, Pi.single_apply,
    Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : w = w' <;> by_cases h3 : a = p <;> simp [h1, h2, h3]

end Generic

end SymPlGH.Evaluation.Odd.Record
