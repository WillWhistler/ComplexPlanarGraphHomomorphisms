module

public import SymPlGH.Literature.CompactOpeningStructuralCoend
public import SymPlGH.Literature.CompactOpeningBraided

/-!
# Balanced grade data in the braided algebraic opening

The original braiding descends for the transparent central passage.
The already descended twist retains its balancing equation, and the
physical projector sum for monodromy is transported verbatim.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory

universe uS vS uC vC w

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [LeftRigidCategory C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J
local notation "O" => Opened IC F
local notation "inc" => inclusion IC F

/-- The monoidal structure on `O`. -/
local instance structuralBraidedOpenedMonoidal : MonoidalCategory O := monoidalOpened J F
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralBraidedOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralBraidedOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J F

variable {Γ : Type w} [Group Γ] {G : StructuralGrading C Γ}

/-- The neutral structural passage descends to the original braiding. -/
@[instance_reducible]
def braidedOpenedOfNeutral (T : G.Balanced) (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (passage : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom) : BraidedCategory O :=
  braidedOpened J F passage (fun A Z => reverseCentralPassage_of_trivialMonodromy J A Z
    (passage A Z) (T.neutral_transparent G (neutral A) Z))

variable (T : G.Balanced)

/-- The descended twist is trivial on the tensor unit. -/
theorem openedBalancedTwist_unit (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (even : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _) :
    (openedBalancedTwist J F T neutral even).app (𝟙_ O) = 𝟙 _ := by
  change source (I := IC) (F := F) (T.twist.app (𝟙_ C)) = source (𝟙 (𝟙_ C))
  rw [T.twist_unit]
  rfl

/-- The balanced tensor equation passes to the actual braided coend. -/
theorem openedBalancedTwist_balanced
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (even : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (passage : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom) (X Y : O) :
    letI := braidedOpenedOfNeutral J F T neutral passage
    (openedBalancedTwist J F T neutral even).app (X ⊗ Y) =
      ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
        ((openedBalancedTwist J F T neutral even).app X ⊗ₘ (openedBalancedTwist J F T neutral even).app Y) := by
  let X₀ : C := X
  let Y₀ : C := Y
  change source (T.twist.app (X₀ ⊗ Y₀)) =
    comp (comp (source (I := IC) (F := F) (β_ X₀ Y₀).hom) (source (β_ Y₀ X₀).hom))
      (tensorArrow J (source (T.twist.app X₀)) (source (T.twist.app Y₀)))
  rw [source_comp, tensorArrow_source, source_comp, T.tensor_twist]

variable [Fintype Γ] (P : GradeProjectors C Γ)

/-- The scalar projector formula for monodromy survives algebraic opening. -/
theorem opened_monodromy_sum
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (passage : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (sectorNeutral : ∀ A : S, P.Homogeneous ((IC).obj A) 1)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • ((P.projection a).app X ⊗ₘ (P.projection b).app Y))
    (X Y : O) : letI := braidedOpenedOfNeutral J F T neutral passage
      (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • (((P.opened J F sectorNeutral).projection a).app X ⊗ₘ
        ((P.opened J F sectorNeutral).projection b).app Y) := by
  let X₀ : C := X
  let Y₀ : C := Y
  change comp (source (I := IC) (F := F) (β_ X₀ Y₀).hom) (source (β_ Y₀ X₀).hom) =
    ∑ a, ∑ b, T.phase a b • tensorArrow J (source ((P.projection a).app X₀))
      (source ((P.projection b).app Y₀))
  simp only [source_comp, tensorArrow_source]
  change (inc).map ((β_ X₀ Y₀).hom ≫ (β_ Y₀ X₀).hom) =
    ∑ a, ∑ b, T.phase a b • (inc).map ((P.projection a).app X₀ ⊗ₘ (P.projection b).app Y₀)
  have eq := congrArg ((inc).map) (monodromy X₀ Y₀)
  simpa only [Functor.map_sum, Functor.map_smul] using eq

end SymPlGH.CompactOpening
