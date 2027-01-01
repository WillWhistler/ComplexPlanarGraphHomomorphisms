module

public import SymPlGH.Evaluation.Symmetric.OpenedHalfBraidingCentral
public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningFunctor

/-!
# Structural arrows of the opening are central in the second opening

See Section 17: the naturality square with `Z` is the old square with `s`, with the coefficient `U` passed through `Z`
in the opposite direction on one side. This extra passage cancels the `Z`-passage past `U`
(Lemma 17.16). Let a monoidal functor `A` from a structural category to an ambient category
carry the objects of the neutral grade to objects with half-braidings, transparent to the central image of a central
functor `J'` of the plus part, such that the images of the arrows between neutral objects and the tensor comparisons
of `A` are morphisms of the centre, and the comparison `τ` of the central images carries the passages of `J'` to the
half-braidings. Then the image in the second opening of every arrow of the first opening between neutral objects
commutes with the two half-braidings (`mapHom_openedCentral`): the image of a pure arrow `[s, x]_B` has the coefficient
`(τ_B ⊗ I) ≫ μ ≫ A(s)`, a composite of three morphisms of the centre, so `openedHalfBraiding_central_of` applies.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
  (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]
  {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : D.Even T ⥤ Center P) [J'.Braided]
  (τ : centralImage J' ≅ centralImage (D.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

/-- The tensor of an even object with a homogeneous object of trivial grade is homogeneous of
    trivial grade. -/
theorem even_tensor_homogeneous {X : C} (B : D.Even T) (hX : D.Homogeneous X 1) :
    D.Homogeneous (B.obj ⊗ X) 1 := by
  have h := D.tensor_homogeneous B.property.1 hX
  rwa [mul_one] at h

variable (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
  (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom)
  (hmap : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (s : X ⟶ X') (U : P),
    (A.map s ▷ U) ≫ ((hb X' hX').β U).hom = ((hb X hX).β U).hom ≫ (U ◁ A.map s))
  (hμ : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (hXX' : D.Homogeneous (X ⊗ X') 1)
    (U : P), (Functor.LaxMonoidal.μ A X X' ▷ U) ≫ ((hb (X ⊗ X') hXX').β U).hom =
      ((Center.tensorObj ⟨A.obj X, hb X hX⟩ ⟨A.obj X', hb X' hX'⟩).2.β U).hom ≫
        (U ◁ Functor.LaxMonoidal.μ A X X'))
  (hτ : ∀ (B : D.Even T) (U : P), (τ.hom.app B ▷ U) ≫ ((hb B.obj B.property.1).β U).hom =
    (centralPassage J' B U).hom ≫ (U ◁ τ.hom.app B))

include hmap hμ hτ in
/-- **The image of an arrow of the first opening between neutral objects is central in the second opening**
(Section 17 and Lemma 17.16). -/
theorem mapHom_openedCentral {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1)
    (g : Hom (centralImage (D.evenCenter T)) F X X') :
    OpenedCentral J' F (hb X hX) (hb X' hX') (transparent X hX) (transparent X' hX') (mapHom A τ g) := by
  induction g using hom_induction with
  | zero =>
    rw [map_zero]
    exact openedCentral_zero J' F _ _ _ _
  | add f f' hf hf' =>
    rw [map_add]
    exact openedCentral_add J' F _ _ _ _ hf hf'
  | pure B s x =>
    rw [mapHom_of]
    have hBX := even_tensor_homogeneous D T B hX
    let τc : J'.obj B ⟶ (show Center P from ⟨A.obj B.obj, hb B.obj B.property.1⟩) := ⟨τ.hom.app B, hτ B⟩
    let μc : (show Center P from ⟨A.obj B.obj, hb B.obj B.property.1⟩) ⊗ (show Center P from ⟨A.obj X, hb X hX⟩) ⟶
        (show Center P from ⟨A.obj (B.obj ⊗ X), hb (B.obj ⊗ X) hBX⟩) :=
      ⟨Functor.LaxMonoidal.μ A B.obj X, hμ B.property.1 hX hBX⟩
    let sc : (show Center P from ⟨A.obj (B.obj ⊗ X), hb (B.obj ⊗ X) hBX⟩) ⟶
        (show Center P from ⟨A.obj X', hb X' hX'⟩) :=
      ⟨A.map s, hmap hBX hX' s⟩
    exact openedHalfBraiding_central_of J' F _ _ _ _ _
      (fun U => centerHom_coefficient J' _ _ ((τc ▷ (show Center P from ⟨A.obj X, hb X hX⟩)) ≫ μc ≫ sc) U) x

end SymPlGH.CompactOpening
