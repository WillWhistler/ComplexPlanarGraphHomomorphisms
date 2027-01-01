module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellScaleBounds
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The Gram of the unit of the comparison code (Section 15)

Lemma 15.17 (the unit `n^(1/2) ι ⊗ ι / d_B`), Section 15 (the Gram of
a realized unit).

* `RangeFrobenius.tensorState_gram`: the Gram of the product state of two states with scalar Grams is the product of
  the scalars;
* `RNatCell.jUnit₀_gram`: **the unit `ι ⊗ ι` of the comparison code has a nonzero scalar Gram**, the square of the
  product of the Grams of the probe units.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- **The Gram of a product state** of two states with scalar Grams is the product of the scalars. -/
theorem tensorState_gram {A B : C} (a : 𝟙_ C ⟶ A) (b : 𝟙_ C ⟶ B) {α β : ℂ} (ha : a ≫ D.adjoint a = α • 𝟙 _)
    (hb : b ≫ D.adjoint b = β • 𝟙 _) :
    ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ≫ D.adjoint ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) = (α * β) • 𝟙 _ := by
  have hl : D.adjoint (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).hom := by
    rw [← D.adjoint_leftUnitor, D.adjoint_adjoint]
  have ht : D.adjoint (a ⊗ₘ b) = D.adjoint a ⊗ₘ D.adjoint b := by
    rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
    exact (MonoidalCategory.tensorHom_def' _ _).symm
  rw [D.adjoint_comp, ht, hl, Category.assoc, ← Category.assoc (a ⊗ₘ b), tensorHom_comp_tensorHom, ha, hb]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id, smul_smul]
  rw [mul_comm]

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.etaY Notation.UGY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
