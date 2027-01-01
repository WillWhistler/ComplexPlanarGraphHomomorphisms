module

public import SymPlGH.Literature.CompactOpeningNeutralSubcategories
public import SymPlGH.Literature.CompactOpeningWhiskering

/-!
# The full even sector as a central functor

The original braiding makes the full even neutral category into a
central functor. Its underlying functor is the original full inclusion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory MonoidalCategory

universe u v w

section BraidedCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

@[instance_reducible]
def ofBraidedIsBraided : (Center.ofBraided C).Braided where
  braided X Y := by
    apply Center.ext
    change 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X)
    rw [Category.id_comp, Category.comp_id]

end BraidedCenter

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)

/-- The central functor of the actual even structural category. -/
abbrev evenCenter : D.Even T ⥤ Center C := (D.evenProperty T).ι ⋙ Center.ofBraided C

/-- `D.evenCenter T` is a braided monoidal functor. -/
instance evenCenter_braided : (D.evenCenter T).Braided := by
  letI := ofBraidedIsBraided (C := C)
  infer_instance

/-- The central image of an object of the even sector is homogeneous of trivial grade. -/
theorem evenCenter_neutral (A : D.Even T) : D.Homogeneous ((centralImage (D.evenCenter T)).obj A) 1 :=
  A.property.1

/-- The twist is the identity on the central image of an object of the even sector. -/
theorem evenCenter_even (A : D.Even T) :
    T.twist.app ((centralImage (D.evenCenter T)).obj A) = 𝟙 _ := A.property.2

/-- `centralImage (D.evenCenter T)` is a full functor. -/
instance evenCenter_image_full : (centralImage (D.evenCenter T)).Full :=
  inferInstanceAs ((D.evenProperty T).ι.Full)

/-- `centralImage (D.evenCenter T)` is a faithful functor. -/
instance evenCenter_image_faithful : (centralImage (D.evenCenter T)).Faithful :=
  inferInstanceAs ((D.evenProperty T).ι.Faithful)

/-- `centralImage (D.evenCenter T)` is an additive functor. -/
instance evenCenter_image_additive : (centralImage (D.evenCenter T)).Additive :=
  inferInstanceAs ((D.evenProperty T).ι.Additive)

/-- `centralImage (D.evenCenter T)` is a `ℂ`-linear functor. -/
instance evenCenter_image_linear : (centralImage (D.evenCenter T)).Linear ℂ :=
  inferInstanceAs ((D.evenProperty T).ι.Linear ℂ)

/-- The central passage of the actual even sector is the ambient braid. -/
theorem evenCenter_passage (A : D.Even T) (X : C) :
    (centralPassage (D.evenCenter T) A X).hom = (β_ (A.obj) X).hom := rfl

end SymPlGH.CompactOpening.GradeProjectors
