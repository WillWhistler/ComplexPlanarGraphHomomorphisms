module

public import SymPlGH.Evaluation.Symmetric.StructuralPalette
public import SymPlGH.Tensor.Symmetry.SymmetryInputCoordinates

/-!
# The structural pointed palette from the even unitary coordinates

See Lemma 17.16 and Theorem 13.32. The even unitary coordinates contain symmetry inputs whose second
opening is faithful and
has a semisimple completion. With the second opening itself as target (the identity functor
covers every object), the structural pointed palette holds for the completed second opening
(`StructuralPointedPalette`, `exists_structuralPointedPalette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced)
  (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))

local notation "J" => GradeProjectors.evenCenter D T
local notation "sectorNeutral" => GradeProjectors.evenCenter_neutral D T
local notation "sectorEven" => GradeProjectors.evenCenter_even D T

variable {D T monodromy}

/-- **The structural pointed palette of the completed second opening** (Lemma 17.16): its scalar
simples are invertible, the grade map is onto with neutral kernel, there are
finitely many invertible labels, at most twice the grades, and every object of the completion is
finitely resolved by the labels. -/
def StructuralPointedPalette (S : SymmetryInput D T monodromy) : Prop :=
  letI : MonoidalCategory (Opened (centralImage (J)) S.fib) := monoidalOpened (J) S.fib
  letI : MonoidalPreadditive (Opened (centralImage (J)) S.fib) := monoidal_opened_preadditive (J) S.fib
  letI : MonoidalLinear ℂ (Opened (centralImage (J)) S.fib) := monoidal_opened_linear (J) S.fib
  letI : LeftRigidCategory (Opened (centralImage (J)) S.fib) := openedLeftRigid (J) S.fib
  letI : BraidedCategory (Opened (centralImage (J)) S.fib) :=
    braidedOpenedOfNeutral (J) S.fib T sectorNeutral (D.evenCenter_passage T)
  letI : MonoidalCategory (Karoubi (Opened (centralImage (J)) S.fib)) := IdempotentCompletion.monoidal
  letI : Linear ℂ (Karoubi (Opened (centralImage (J)) S.fib)) := karoubiLinear ℂ
  letI : MonoidalPreadditive (Karoubi (Opened (centralImage (J)) S.fib)) := karoubi_monoidal_preadditive
  letI : MonoidalLinear ℂ (Karoubi (Opened (centralImage (J)) S.fib)) := karoubi_monoidal_linear
  letI : LeftRigidCategory (Karoubi (Opened (centralImage (J)) S.fib)) := IdempotentCompletion.leftRigid
  letI : BraidedCategory (Karoubi (Opened (centralImage (J)) S.fib)) := IdempotentCompletion.braided
  (∀ X : Karoubi (Opened (centralImage (J)) S.fib), ScalarSimple X → Nonempty (TensorInverse X)) ∧
    Function.Surjective ((GradeProjectors.toStructuralGrading
      (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).labelGrade
        (openedKaroubiUnit_scalarSimple (J) S.fib)) ∧
    (GradeProjectors.toStructuralGrading
      (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).NeutralKernel
        (openedKaroubiBalancedOfMonodromySum (J) S.fib T D sectorNeutral sectorNeutral sectorEven
          (D.evenCenter_passage T) monodromy) (openedKaroubiUnit_scalarSimple (J) S.fib) ∧
    Finite (InvertibleLabel (Karoubi (Opened (centralImage (J)) S.fib))) ∧
    Nat.card (InvertibleLabel (Karoubi (Opened (centralImage (J)) S.fib))) ≤ 2 * Nat.card Γ ∧
    ∀ W : Karoubi (Opened (centralImage (J)) S.fib),
      FiniteResolution (fun a : InvertibleLabel (Karoubi (Opened (centralImage (J)) S.fib)) =>
        (IdempotentCompletion.liftFunctor (𝟭 (Opened (centralImage (J)) S.fib))).obj a.obj) W

/-- **The structural pointed palette from the even unitary coordinates** (Lemmas 17.16 and 13.33, Theorem 13.32 and
Section 17): the symmetry inputs of the even unitary coordinates, with the square of the twist on neutral objects and
live grades, give the structural pointed palette of the completed second opening, its identity functor covering every
object. -/
theorem exists_structuralPointedPalette (d : MonoidalDagger C)
    (h : Tensor.Symmetry.EvenUnitaryCoordinates D T monodromy d)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0) :
    ∃ S : SymmetryInput D T monodromy, StructuralPointedPalette S := by
  obtain ⟨S, -, -, -, -, faithful, semisimple⟩ := h
  let _ : MonoidalCategory (Opened (centralImage (J)) S.fib) := monoidalOpened (J) S.fib
  let _ : MonoidalPreadditive (Opened (centralImage (J)) S.fib) := monoidal_opened_preadditive (J) S.fib
  exact ⟨S, structural_finitePointedPalette S (P := Opened (centralImage (J)) S.fib) faithful
    sourceSquare support semisimple (𝟭 _) (fun W => ⟨W, 𝟙 W, 𝟙 W, Category.id_comp _⟩)⟩

end SymPlGH.Evaluation.Symmetric
