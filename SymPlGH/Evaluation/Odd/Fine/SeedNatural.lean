module

public import SymPlGH.Evaluation.Odd.Fine.OpenedCompression
public import SymPlGH.Evaluation.Odd.Fine.CarrierBim
public import SymPlGH.Evaluation.Odd.Fine.LetterProduct

/-!
# Opened seeds are natural for literal maps of carriers (Section 15)

Section 15 (the opened seeds `x ↦ x ((Vᴴ η) ⊗ w)`), Lemma 15.16.

For a matrix `φ : Y₁ → Y₂` with `1 ⊗ φ` a bimodule matrix, the opened seed of a vector `w` followed by
the compression of `1 ⊗ φ` is the opened seed of `φ w` (`OpenedCarrierData.seed_comp_cmpHom`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

variable {D₁ D₂ : OpenedCarrierData laws std hV hp}

/-- Compressing the identity tensored with `φ` by the two isometries `W` gives the identity
    tensored with `φ`. -/
theorem cmpW_one_kron (φ : Matrix D₂.Y D₁.Y ℂ) :
    D₂.Wᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * D₁.W = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ φ := by
  rw [W_adj, W, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hV.iso, Matrix.one_mul,
    Matrix.mul_one]

/-- `1 ⊗ₖ φ` maps the seed column of `w` to the seed column of `φ w`. -/
theorem one_kron_mul_seedCol (φ : Matrix D₂.Y D₁.Y ℂ) (w : Matrix D₁.Y Unit ℂ) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ φ) * D₁.seedCol w = D₂.seedCol (φ * w) := by
  ext ⟨i, y⟩ ⟨⟩
  simp only [seedCol, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, id, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  ring

/-- **The opened seed is natural for a literal map of carriers.** -/
theorem seed_comp_cmpHom {w : Matrix D₁.Y Unit ℂ} (hw : D₁.PassesLiterally w) (φ : Matrix D₂.Y D₁.Y ℂ)
    (hb : IsBimMat D₁ D₂ ((1 : Matrix X X ℂ) ⊗ₖ φ)) (hw' : D₂.PassesLiterally (φ * w)) :
    D₁.seed hw ≫ cmpHom _ hb = D₂.seed hw' := by
  apply BimCat.mat_injective
  rw [BimCat.mat_comp]
  change BimCat.mat (cmpHom _ hb) * Fine.unitColumns _ D₁.letter.bim (D₁.seedVec w) =
    Fine.unitColumns _ D₂.letter.bim (D₂.seedVec (φ * w))
  rw [mat_comp_unitColumns]
  congr 1
  change D₂.Wᴴ * ((1 : Matrix X X ℂ) ⊗ₖ φ) * D₁.W * D₁.seedCol w = D₂.seedCol (φ * w)
  rw [cmpW_one_kron, one_kron_mul_seedCol]

end OpenedCarrierData

end SymPlGH.Evaluation.Odd.Fine
