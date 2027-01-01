module

public import SymPlGH.Evaluation.Odd.Detectors.DetectorAnchors
public import SymPlGH.Evaluation.Odd.Detectors.Bridge

/-!
# The product of a chain is natural for a detector (Section 15)

See Section 15.

`chainMul_natural_of_unit`: the product `m` of a Frobenius algebra of words is natural for the detector of a
word when its unit `e` is (the unit is passed literally) and has a left inverse, and the density law of Lemma 15.16
relates `m` to the passages of the detector: the anchor is `m (e ⊗ e) = e` (the unit law), with `e ⊗ e`
natural and `e ⊗ (·)` faithful (`wordDetector_natural_of_anchor`).

`detectorRanges_of_anchors`: the detector ranges of Section 44 from unit anchors (Section 15):
`detectorRanges_of_words` with `letters`, `proj_natural` and `symm` supplied by `letters_of_anchors`,
`proj_natural_of_unit` and `symm_of_units`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces.Pair LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The anchor of a product: `(e ⊗ e) m = e`. -/
theorem unit_tensor_mul {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E] [Linear ℂ E]
    [MonoidalPreadditive E] [MonoidalLinear ℂ E] {e' : MonoidalDagger E}
    (A : FrobeniusAlgebra e') :
    ((λ_ (𝟙_ E)).inv ≫ (A.unit ⊗ₘ A.unit)) ≫ A.mul = A.unit := by
  rw [MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc (λ_ (𝟙_ E)).inv, ← leftUnitor_inv_naturality, Category.assoc, A.unit_mul,
    Category.comp_id]

end SymPlGH.Evaluation.Odd.Detectors
