module

public import SymPlGH.Literature.CompactOpeningStructuralCoendBraided
public import SymPlGH.Literature.CompactOpeningStructuralKaroubi
public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Core.IdempotentCompletionSymmetric

/-!
# The fermion of the structural opening on a neutral object

See Section 17: for a summand of `Z` in `D'` the splitting projection intertwines the passages, hence the summand
inherits the half-braiding by compression. This applies to `f` (Lemma 17.16).
Let `f` be a label of the idempotent completion of the structural opening that is homogeneous of the neutral grade.
Then `f` is the summand `⟨X₁, p₁⟩` of a neutral object `X₁` of the structural category, cut by an idempotent `p₁` of
the opening (`exists_neutral_summand`): split the neutral grade projector of the underlying object in the structural
category, and conjugate the idempotent of `f` into its range. If moreover the self-braiding of `f` is `-1`, so is
the self-braiding of the summand, read on the opening: `(p₁ ⊗ p₁) β_(X₁,X₁) = -(p₁ ⊗ p₁)`
(`summand_selfBraiding`), the braiding of the opening being the original braiding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)
  (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "J" => GradeProjectors.evenCenter D T
local notation "O" => Opened (centralImage (J)) F
local notation "src" => inclusion (centralImage (J)) F
local notation "DK" => GradeProjectors.karoubi (GradeProjectors.opened (J) F D (GradeProjectors.evenCenter_neutral D T))

/-- The monoidal structure on `O`. -/
local instance fermionStrOpenedMonoidal : MonoidalCategory (O) := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance fermionStrOpenedPreadditive : MonoidalPreadditive (O) := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance fermionStrOpenedLinear : MonoidalLinear ℂ (O) := monoidal_opened_linear (J) F
/-- The braiding on `O`. -/
local instance fermionStrOpenedBraided : BraidedCategory (O) :=
  braidedOpenedOfNeutral (J) F T (GradeProjectors.evenCenter_neutral D T) (D.evenCenter_passage T)
/-- The monoidal structure on `Karoubi (O)`. -/
local instance fermionStrKaroubiMonoidal : MonoidalCategory (Karoubi (O)) := IdempotentCompletion.monoidal
/-- The braiding on `Karoubi (O)`. -/
local instance fermionStrKaroubiBraided : BraidedCategory (Karoubi (O)) := IdempotentCompletion.braided

/-- **A label of the neutral grade is a summand of a neutral object of the structural category**, cut by an
idempotent of the opening. -/
theorem exists_neutral_summand (Y : Karoubi (O))
    (hY : (DK).Homogeneous Y 1) :
    ∃ (X₁ : C) (_ : D.Homogeneous X₁ 1) (p₁ : @Quiver.Hom (O) _ X₁ X₁) (hp₁ : p₁ ≫ p₁ = p₁),
      Nonempty (Y ≅ ⟨X₁, p₁, hp₁⟩) := by
  let X : C := Y.X
  obtain ⟨X₁, i, e, ie, ei⟩ := IsIdempotentComplete.idempotents_split X ((D.projection 1).app X)
    (D.idempotent X 1)
  let πO : Y.X ⟶ Y.X :=
    ((GradeProjectors.opened (J) F D (GradeProjectors.evenCenter_neutral D T)).projection 1).app Y.X
  let X₁O : O := X₁
  let eO : Y.X ⟶ X₁O := (src).map e
  let iO : X₁O ⟶ Y.X := (src).map i
  -- the neutral grade projector absorbs the idempotent of `Y` on both sides
  have right : Y.p ≫ πO = Y.p := congrArg Karoubi.Hom.f hY
  have left : πO ≫ Y.p = Y.p := by
    have nat := ((GradeProjectors.opened (J) F D (GradeProjectors.evenCenter_neutral D T)).projection 1).naturality
      Y.p
    change Y.p ≫ πO = πO ≫ Y.p at nat
    rw [← nat, right]
  have neutral : D.Homogeneous X₁ 1 := by
    have nat := (D.projection 1).naturality i
    change i ≫ (D.projection 1).app X = (D.projection 1).app X₁ ≫ i at nat
    have h1 : (D.projection 1).app X₁ = (D.projection 1).app X₁ ≫ i ≫ e := by
      rw [ie]
      exact (Category.comp_id _).symm
    change (D.projection 1).app X₁ = 𝟙 X₁
    rw [h1, ← Category.assoc, ← nat, Category.assoc, ← ei]
    change i ≫ (e ≫ i) ≫ e = 𝟙 X₁
    rw [Category.assoc, reassoc_of% ie, ie]
  have ss : eO ≫ iO = πO := by
    change (src).map e ≫ (src).map i = (src).map ((D.projection 1).app X)
    rw [← Functor.map_comp, ei]
  let p₁ : X₁O ⟶ X₁O := iO ≫ Y.p ≫ eO
  have hp₁ : p₁ ≫ p₁ = p₁ := by
    change (iO ≫ Y.p ≫ eO) ≫ (iO ≫ Y.p ≫ eO) = iO ≫ Y.p ≫ eO
    simp only [Category.assoc]
    rw [reassoc_of% ss, reassoc_of% right, Y.idem_assoc]
  refine ⟨X₁, neutral, p₁, hp₁, ⟨⟨⟨Y.p ≫ eO, ?_⟩, ⟨iO ≫ Y.p, ?_⟩, ?_, ?_⟩⟩⟩
  · change Y.p ≫ (Y.p ≫ eO) ≫ (iO ≫ Y.p ≫ eO) = Y.p ≫ eO
    simp only [Category.assoc]
    rw [reassoc_of% ss, reassoc_of% right, Y.idem_assoc, Y.idem_assoc]
  · change (iO ≫ Y.p ≫ eO) ≫ (iO ≫ Y.p) ≫ Y.p = iO ≫ Y.p
    simp only [Category.assoc]
    rw [reassoc_of% ss, reassoc_of% right, Y.idem, Y.idem]
  · apply Karoubi.hom_ext
    change (Y.p ≫ eO) ≫ (iO ≫ Y.p) = Y.p
    simp only [Category.assoc]
    rw [reassoc_of% ss, reassoc_of% right, Y.idem]
  · apply Karoubi.hom_ext
    change (iO ≫ Y.p) ≫ (Y.p ≫ eO) = iO ≫ Y.p ≫ eO
    simp only [Category.assoc]
    rw [Y.idem_assoc]

/-- **The self-braiding `-1` passes to a summand presentation**: read on the opening, the braiding of the neutral
object cut by the idempotent is `-1`. -/
theorem summand_selfBraiding {Y : Karoubi (O)} (hβ : (β_ Y Y).hom = -𝟙 (Y ⊗ Y)) {X₁ : O}
    {p₁ : X₁ ⟶ X₁} {hp₁ : p₁ ≫ p₁ = p₁} (φ : Y ≅ ⟨X₁, p₁, hp₁⟩) :
    (p₁ ⊗ₘ p₁) ≫ (β_ X₁ X₁).hom = -(p₁ ⊗ₘ p₁) := by
  have nat := BraidedCategory.braiding_naturality φ.hom φ.hom
  have inv_hom : (φ.inv ⊗ₘ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom) = 𝟙 _ := by
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]
  have hβ₁ : (β_ (⟨X₁, p₁, hp₁⟩ : Karoubi (O)) ⟨X₁, p₁, hp₁⟩).hom =
      -𝟙 ((⟨X₁, p₁, hp₁⟩ : Karoubi (O)) ⊗ ⟨X₁, p₁, hp₁⟩) := by
    calc (β_ (⟨X₁, p₁, hp₁⟩ : Karoubi (O)) ⟨X₁, p₁, hp₁⟩).hom
        = ((φ.inv ⊗ₘ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom)) ≫ (β_ (⟨X₁, p₁, hp₁⟩ : Karoubi (O)) ⟨X₁, p₁, hp₁⟩).hom := by
          rw [inv_hom, Category.id_comp]
      _ = (φ.inv ⊗ₘ φ.inv) ≫ (β_ Y Y).hom ≫ (φ.hom ⊗ₘ φ.hom) := by
          rw [Category.assoc, nat]
      _ = -((φ.inv ⊗ₘ φ.inv) ≫ (φ.hom ⊗ₘ φ.hom)) := by
          rw [hβ, Preadditive.neg_comp, Category.id_comp, Preadditive.comp_neg]
      _ = -𝟙 ((⟨X₁, p₁, hp₁⟩ : Karoubi (O)) ⊗ ⟨X₁, p₁, hp₁⟩) := by
          rw [inv_hom]
  exact congrArg Karoubi.Hom.f hβ₁

end SymPlGH.CompactOpening
