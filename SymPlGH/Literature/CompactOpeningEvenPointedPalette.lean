module

public import SymPlGH.Literature.CompactOpeningEvenCenter
public import SymPlGH.Literature.CompactOpeningEvenUnitCorners
public import SymPlGH.Literature.CompactOpeningStructuralPointedAssembly

/-!
# Pointedness from the actual even fibre

For the full even sector, the coend has a scalar unit and its neutral
positive-twist corners are sums of that unit. These conclusions give
the finite pointed palette without separate unit-copy hypotheses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe u v uP vP w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)

local notation "E" => GradeProjectors.Even D T
local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T
local notation "sectorEven" => GradeProjectors.evenCenter_even D T

variable (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ]

local notation "O" => Opened (centralImage (J)) F
local notation "inc" => inclusion (centralImage (J)) F
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance evenPointedOpenedMonoidal : MonoidalCategory O := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance evenPointedOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance evenPointedOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear (J) F
/-- `O` is left rigid: every object has a left dual. -/
local instance evenPointedOpenedLeftRigid : LeftRigidCategory O := openedLeftRigid (J) F
/-- The braiding on `O`. -/
local instance evenPointedOpenedBraided : BraidedCategory O :=
  braidedOpenedOfNeutral (J) F T sectorNeutral (D.evenCenter_passage T)
/-- The monoidal structure on `K`. -/
local instance evenPointedKaroubiMonoidal : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance evenPointedKaroubiLinear : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance evenPointedKaroubiPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance evenPointedKaroubiMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance evenPointedKaroubiLeftRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance evenPointedKaroubiBraided : BraidedCategory K := IdempotentCompletion.braided

local notation "grades" => GradeProjectors.toStructuralGrading
  (GradeProjectors.karoubi (GradeProjectors.opened (J) F D sectorNeutral))
local notation "unitSimple" => openedKaroubiUnit_scalarSimple (J) F

variable {P : Type uP} [Category.{vP} P] [Preadditive P]

/-- The full even fibre gives the scalar unit, even unit copies and finite
pointed label resolutions of the actual structural opening. -/
theorem evenFibre_finitePointedPalette [(inc).Faithful]
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))
    (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0)
    {d : E → ℕ} (B : ∀ A, Module.Basis (Fin (d A)) ℂ (F.obj A))
    (semisimple : StructuralGrading.Semisimple (C := K)) (H : O ⥤ P) [H.Additive]
    (cover : ∀ W : P, ∃ (X : O) (i : W ⟶ H.obj X) (p : H.obj X ⟶ W), i ≫ p = 𝟙 W) :
    let twist := openedKaroubiBalancedOfMonodromySum (J) F T D sectorNeutral sectorNeutral
      sectorEven (D.evenCenter_passage T) monodromy
    (∀ X, ScalarSimple X → (grades).homogeneous X 1 → twist.twist.app X = -𝟙 X →
      ∃ (Y : K) (cup : 𝟙_ K ⟶ Y ⊗ X) (cap : Y ⊗ X ⟶ 𝟙_ K),
        cup ≫ cap = 𝟙 (𝟙_ K) ∧ twist.twist.app X = selfExchangeCurl cup cap) →
    (∀ X : K, ScalarSimple X → Nonempty (TensorInverse X)) ∧
      Function.Surjective ((grades).labelGrade (unitSimple)) ∧ (grades).NeutralKernel twist (unitSimple) ∧
      Finite (InvertibleLabel K) ∧ Nat.card (InvertibleLabel K) ≤ 2 * Nat.card Γ ∧
      ∀ W : Karoubi P,
        FiniteResolution (fun a : InvertibleLabel K => (IdempotentCompletion.liftFunctor H).obj a.obj) W := by
  intro twist curl
  have sectors : ∀ X, D.Homogeneous X 1 → T.twist.app X = 𝟙 X →
      ∃ A : E, Nonempty ((centralImage (J)).obj A ≅ X) := by
    intro X graded even
    exact ⟨⟨X, graded, even⟩, ⟨Iso.refl X⟩⟩
  exact openedKaroubi_finitePointedPalette (J) F T D sectorNeutral sectorNeutral sectorEven
    (D.evenCenter_passage T) monodromy support (unitSimple) semisimple H cover
    (openedKaroubi_even_unitCopies (J) F T D sectorNeutral sectorNeutral sectorEven sourceSquare sectors B semisimple)
    (openedKaroubi_twistSquare (J) F T D sectorNeutral sectorNeutral sectorEven sourceSquare) curl

end SymPlGH.CompactOpening
