module

public import SymPlGH.Paper.Section15PiecesChartSignedFibreAlgGeneric

/-!
# A self-adjoint idempotent map of the calculus read as a left multiplication (Lemma 15.72, Step 8)

For the fibre algebra `F` of a special dagger Frobenius algebra of a calculus read in signed coordinates
(`SignedFrobData`), a self-adjoint idempotent map `P` of the calculus whose reading is the left multiplication by `p`
makes `p` a self-adjoint idempotent of `F`: `p p = p`, `p^* = p`.

* `SignedFrobData.mul_self_of_reading`, `SignedFrobData.sstar_of_reading`.

Paper: Lemma 15.72 (Step 8, the numbered summands cut by `e` are read as summands of the fibre algebra).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

universe u

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

variable {Fr : MatFrame.{u}} {K : CutCalc Fr} {ω : CutSignedCoords K}

namespace SignedFrobData

variable {X I : Fr.Obj} (D : SignedFrobData ω X I) {P : Matrix (Fr.L X) (Fr.L X) ℂ} {p : Fin D.fibreAlgebra.N → ℂ}

/-- **An idempotent map of the calculus read as `L_p` makes `p` idempotent.** -/
theorem mul_self_of_reading (hP : P ∈ K.maps X X) (hPP : P * P = P)
    (hr : (ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat p) :
    D.fibreAlgebra.mul p p = p := by
  apply leftMat_injective
  rw [leftMat_mul, ← hr, Matrix.submatrix_mul_equiv, ← ω.comp _ _ hP hP, hPP]

/-- **A self-adjoint map of the calculus read as `L_p` makes `p` self-adjoint.** -/
theorem sstar_of_reading (hP : P ∈ K.maps X X) (hPs : Pᴴ = P)
    (hr : (ω.ω X X P).submatrix D.fibreAlgebraE.symm D.fibreAlgebraE.symm = D.fibreAlgebra.leftMat p) :
    D.fibreAlgebra.sstar p = p := by
  apply leftMat_injective
  rw [leftMat_star, ← hr, Matrix.conjTranspose_submatrix, ← ω.adj _ hP, hPs]

end SignedFrobData

end SymPlGH.Paper.Section15Steps
