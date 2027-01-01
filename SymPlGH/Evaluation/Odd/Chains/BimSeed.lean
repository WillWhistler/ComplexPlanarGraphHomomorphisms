module

public import SymPlGH.Evaluation.Odd.Chains.BimWire
public import SymPlGH.Evaluation.Odd.Fine.BalFrobeniusUnit

/-!
# The seed of the wire in the bimodules over the reference (Section 44)

See Section 44.

A vector `ε` of a bimodule `M` on which the two actions of the reference agree
(`r(y) ε = l(y) ε`) is the value at the unit of a map of bimodules from the regular bimodule,
`x ↦ x ε` (`BimCat.seedHom`, with matrix the unit columns `b_j ε`). It is an isometry exactly when
`ε` reads the trace of the normalization, `⟨ε, l(x) ε⟩ = τ(x)` (`BimCat.seedHom_iso`).
`BimCat.seedWire`: the wire of the chains on `M` with this seed.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix MulOpposite EndAlgebra.FrobeniusProbe

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

namespace BimCat

/-- **The seed of a central vector**: `x ↦ x ε`, a map of bimodules from the regular bimodule. -/
def seedHom (M : BimCat F) (ε : Matrix M.bim.ι Unit ℂ)
    (central : ∀ y : Kᵐᵒᵖ, M.bim.right y * ε = M.bim.left (unop y) * ε) : 𝟙_ (BimCat F) ⟶ M :=
  ofMat (Fine.unitColumns F M.bim ε) (fun a => Fine.unitColumns_left M.bim ε a)
    (fun b => Fine.unitColumns_right M.bim ε central b)

/-- The matrix of the seed map of `M` given by a central column `ε` is the unit-column matrix of
    `ε`. -/
theorem mat_seedHom (M : BimCat F) (ε : Matrix M.bim.ι Unit ℂ) (central) :
    mat (seedHom M ε central) = Fine.unitColumns F M.bim ε := rfl

/-- **The seed is an isometry** when the vector reads the trace of the normalization. -/
theorem seedHom_iso (M : BimCat F) (ε : Matrix M.bim.ι Unit ℂ) (central)
    (trace : ∀ x : K, (εᴴ * M.bim.left x * ε) () () = F.τ x) :
    seedHom M ε central ≫ bimMonoidalDagger.adjoint (seedHom M ε central) = 𝟙 _ := by
  apply mat_injective
  change (mat (seedHom M ε central))ᴴ * mat (seedHom M ε central) = 1
  rw [mat_seedHom]
  ext i j
  have e0 : ((Fine.unitColumns F M.bim ε)ᴴ * Fine.unitColumns F M.bim ε) i j =
      ((M.bim.left (F.b i) * ε)ᴴ * (M.bim.left (F.b j) * ε)) () () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fine.unitColumns, Matrix.of_apply]
  have e : ((Fine.unitColumns F M.bim ε)ᴴ * Fine.unitColumns F M.bim ε) i j =
      (εᴴ * M.bim.left (F.b i * F.b j) * ε) () () := by
    rw [e0, conjTranspose_mul, ← M.bim.left_star, F.sa i, map_mul]
    simp only [Matrix.mul_assoc]
  rw [e, trace, F.orthonormal, Matrix.one_apply]

end BimCat

end SymPlGH.Evaluation.Odd.Chains
