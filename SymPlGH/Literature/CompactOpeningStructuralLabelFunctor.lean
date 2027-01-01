module

public import SymPlGH.Literature.CompactOpeningStructuralPointed
public import SymPlGH.Literature.CompactOpeningCompletedOrbit

/-!
# Structural labels in the full compact opening

A strong monoidal inclusion carries the structural representative family,
with its unit, tensor and inverse comparisons, to the full palette.
The algebraic retract resolutions pass to the completed category.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

universe u v w uP vP

section MonoidalImages

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : Type uP} [Category.{vP} P] [MonoidalCategory P] (F : C ⥤ P) [F.Monoidal]

/-- Strong monoidal functors carry actual two-sided tensor inverses. -/
noncomputable def TensorInverse.map {X : C} (h : TensorInverse X) : TensorInverse (F.obj X) where
  inverse := F.obj h.inverse
  tensorInverseIso := Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso h.tensorInverseIso ≪≫
    (Functor.Monoidal.εIso F).symm
  inverseTensorIso := Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso h.inverseTensorIso ≪≫
    (Functor.Monoidal.εIso F).symm

namespace InvertibleLabel

/-- The palette representative at the group identity is the palette tensor unit. -/
noncomputable def mappedUnitIso : F.obj ((1 : InvertibleLabel C).obj) ≅ 𝟙_ P :=
  F.mapIso unitIso ≪≫ (Functor.Monoidal.εIso F).symm

/-- The palette tensor product of two representatives represents their product label. -/
noncomputable def mappedTensorIso (a b : InvertibleLabel C) :
    F.obj a.obj ⊗ F.obj b.obj ≅ F.obj (a * b).obj :=
  Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (tensorIso a b)

end InvertibleLabel
end MonoidalImages

section CompletedResolutions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [BraidedCategory C]
  {Γ : Type w} [Group Γ] (G : StructuralGrading C Γ) {T : G.Balanced}
  (neutral : G.NeutralNormalForm T) (semisimple : StructuralGrading.Semisimple (C := C))
  {P : Type uP} [Category.{vP} P] [Preadditive P] [Linear ℂ P]
  (F : C ⥤ P) [F.Additive]
  (cover : ∀ W : P, ∃ (X : C) (i : W ⟶ F.obj X) (p : F.obj X ⟶ W), i ≫ p = 𝟙 W)
  {d : ComplexDagger P} (N : CStarNorm d)

end CompletedResolutions
end SymPlGH.CompactOpening
