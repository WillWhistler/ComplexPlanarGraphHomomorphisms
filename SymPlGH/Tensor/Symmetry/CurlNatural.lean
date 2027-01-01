module

public import SymPlGH.Literature.RightTensorCurl
public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The dagger curl is natural when mates commute with the adjoint

Theorem 13.32 (the curl `(1 s^*)(c 1)(1 s)` of a cup and its adjoint) and
Lemma 13.33. In a braided monoidal dagger category with right duals in which the mate of
the adjoint is the adjoint of the mate, the curl `θ_X = (1 ⊗ η_X^*)(c_{X,X} ⊗ 1)(1 ⊗ η_X)` is
natural (`rightTensorCurl_natural`). The arrow `f` passes into the cup as its mate
(`η_X (f ⊗ 1) = η_Y (1 ⊗ fᘁ)`), through the crossing by naturality of the braiding, and out of
the adjoint cap as the mate again (`(f ⊗ 1) η_Y^* = (1 ⊗ fᘁ) η_X^*`, the adjoint of the cup
identity for `f^*`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [RightRigidCategory C] (d : MonoidalDagger C)

omit [BraidedCategory C] in
/-- The adjoint cap passes a mate when mates commute with the adjoint. -/
theorem whiskerRight_comp_adjointCup (mate : ∀ {X Y : C} (f : X ⟶ Y), d.adjoint (fᘁ) = (d.adjoint f)ᘁ)
    {X Y : C} (f : X ⟶ Y) :
    f ▷ (Yᘁ) ≫ d.adjoint (η_ Y (Yᘁ)) = X ◁ (fᘁ) ≫ d.adjoint (η_ X (Xᘁ)) := by
  have h := congrArg d.adjoint (coevaluation_comp_rightAdjointMate (d.adjoint f))
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    d.adjoint_adjoint, ← mate, d.adjoint_adjoint] at h
  exact h.symm

/-- **The dagger curl is natural** when mates commute with the adjoint. -/
theorem rightTensorCurl_natural (mate : ∀ {X Y : C} (f : X ⟶ Y), d.adjoint (fᘁ) = (d.adjoint f)ᘁ)
    {X Y : C} (f : X ⟶ Y) :
    f ≫ rightTensorCurl (η_ Y (Yᘁ)) (d.adjoint (η_ Y (Yᘁ))) (β_ Y Y).hom =
      rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom ≫ f := by
  have cup := coevaluation_comp_rightAdjointMate f
  have cap := whiskerRight_comp_adjointCup d mate f
  simp only [rightTensorCurl, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, cap, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, cup,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

end SymPlGH.Tensor.Symmetry
