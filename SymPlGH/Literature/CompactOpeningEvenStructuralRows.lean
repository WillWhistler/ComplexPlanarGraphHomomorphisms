module

public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningStructuralRows

/-!
# Finite rows for the full even structural opening

In the neutral grade the full even sector represents the Hom read
from the coend by a right mate. Natural orthogonal projectors separate
different grades, so the finite read applies to the entire structure.
-/

@[expose] public section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)

local notation "E" => GradeProjectors.Even D T
local notation "I" => centralImage (GradeProjectors.evenCenter D T)

variable (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.Monoidal] [F.Additive] [F.Linear ℂ]

/-- Every structural coend Hom is finite dimensional using the actual full even sector. -/
theorem finiteDimensional_evenOpened_hom
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (finiteFibre : ∀ A : E, FiniteDimensional ℂ (F.obj A : Type))
    (X Y : Opened (I) F) : FiniteDimensional ℂ (X ⟶ Y) := by
  have sectors (A : E) : D.Homogeneous ((I).obj A) 1 ∧ T.twist.app ((I).obj A) = 𝟙 _ :=
    ⟨D.evenCenter_neutral T A, D.evenCenter_even T A⟩
  have lifts (A : C) (h : D.Homogeneous A 1) (even : T.twist.app A = 𝟙 A) :
      ∃ S : E, Nonempty ((I).obj S ≅ A) :=
    ⟨⟨A, h, even⟩, ⟨Iso.refl A⟩⟩
  have separates {A B : C} {a b : Γ} (hA : D.Homogeneous A a) (hB : D.Homogeneous B b)
      (ne : a ≠ b) (f : A ⟶ B) : f = 0 := by
    have natural := (D.projection a).naturality f
    change (f ≫ (D.projection a).app B) = (D.projection a).app A ≫ f at natural
    rw [D.other_zero hB ne, hA, Limits.comp_zero] at natural
    exact (Category.id_comp f).symm.trans natural.symm
  exact D.toStructuralGrading.finiteDimensional_opened_hom T.twist sectors sq lifts separates finiteFibre X Y

/-- The positive structural coend has scalar-simple resolutions after taking retracts. -/
theorem evenOpenedKaroubi_semisimple
    (sq : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (finiteFibre : ∀ A : E, FiniteDimensional ℂ (F.obj A : Type))
    (d : ComplexDagger (Opened (I) F)) (rows : ∀ X, d.RowState X) :
    letI := karoubiLinear (C := Opened (I) F) ℂ
    StructuralGrading.Semisimple (C := Karoubi (Opened (I) F)) :=
  opened_karoubi_semisimple (I) F d rows (D.finiteDimensional_evenOpened_hom T F sq finiteFibre)

end SymPlGH.CompactOpening.GradeProjectors
