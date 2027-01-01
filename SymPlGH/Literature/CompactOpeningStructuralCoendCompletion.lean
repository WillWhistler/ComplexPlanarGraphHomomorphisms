module

public import SymPlGH.Literature.CompactOpeningStructuralCoendBraided
public import SymPlGH.Literature.CompactOpeningStructuralKaroubiBraided

/-!
# Structural grading of the idempotent-complete algebraic opening

This assembles the descended projectors, balanced twist, monodromy and
chosen duals on the actual Karoubi completion of the braided coend.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe uS vS uC vC w

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [LeftRigidCategory C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J
local notation "O" => Opened IC F
local notation "inc" => inclusion IC F
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance structuralCompleteOpenedMonoidal : MonoidalCategory O := monoidalOpened J F
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralCompleteOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralCompleteOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J F
/-- `O` is left rigid: every object has a left dual. -/
local instance structuralCompleteOpenedLeftRigid : LeftRigidCategory O := openedLeftRigid J F
/-- The monoidal structure on `K`. -/
local instance structuralCompleteKaroubiMonoidal : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance structuralCompleteKaroubiLinear : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance structuralCompleteKaroubiPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance structuralCompleteKaroubiMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance structuralCompleteKaroubiLeftRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid

variable {Γ : Type w} [Group Γ] [Fintype Γ] {G : StructuralGrading C Γ}

/-- The compact algebraic coend and its idempotent completion carry the
balanced structural grading read by the pointedness proof. -/
def openedKaroubiBalancedOfMonodromySum (T : G.Balanced) (D : GradeProjectors C Γ)
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1)
    (even : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (passage : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)) :
    letI := braidedOpenedOfNeutral J F T neutral passage
    letI := IdempotentCompletion.braided (C := O)
    (D.opened J F sectorNeutral).karoubi.toStructuralGrading.Balanced := by
  letI := braidedOpenedOfNeutral J F T neutral passage
  letI := IdempotentCompletion.braided (C := O)
  exact karoubiBalancedOfMonodromySum (D.opened J F sectorNeutral)
    (openedBalancedTwist J F T neutral even) (openedBalancedTwist_unit J F T neutral even)
    (openedBalancedTwist_balanced J F T neutral even passage) T.phase T.phase_unit
    (opened_monodromy_sum J F T D neutral passage sectorNeutral monodromy)

omit [BraidedCategory C] [LeftRigidCategory C] in
/-- Homogeneous source objects give homogeneous objects of the actual
idempotent-complete opening. -/
theorem GradeProjectors.openedKaroubi_homogeneous (D : GradeProjectors C Γ)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1) {X : C} {g : Γ}
    (homogeneous : D.Homogeneous X g) :
    (D.opened J F sectorNeutral).karoubi.Homogeneous ((toKaroubi O).obj ((inc).obj X)) g := by
  apply (GradeProjectors.karoubi_homogeneous_iff _ _ _).mpr
  change 𝟙 ((inc).obj X) ≫ (inc).map ((D.projection g).app X) = 𝟙 ((inc).obj X)
  rw [Category.id_comp]
  exact congrArg ((inc).map) homogeneous

omit [BraidedCategory C] [LeftRigidCategory C] in
/-- Faithfulness of the algebraic opening carries live grade witnesses to
its idempotent completion. -/
theorem GradeProjectors.openedKaroubi_support (D : GradeProjectors C Γ)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1) [(inc).Faithful]
    (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0) (g : Γ) :
    ∃ X, (D.opened J F sectorNeutral).karoubi.Homogeneous X g ∧ 𝟙 X ≠ 0 := by
  obtain ⟨X, hX, live⟩ := support g
  refine ⟨(toKaroubi O).obj ((inc).obj X), D.openedKaroubi_homogeneous J F sectorNeutral hX, ?_⟩
  intro zero
  have eq := congrArg Karoubi.Hom.f zero
  change (inc).map (𝟙 X) = 0 at eq
  apply live
  exact (inc).map_injective (eq.trans ((inc).map_zero X X).symm)

end SymPlGH.CompactOpening
