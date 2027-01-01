module

public import SymPlGH.Literature.CompactOpeningEvenPointedPalette

/-!
# The structural pointed palette from the symmetry inputs

See Lemma 17.16 and Theorem 13.32.

For a braided, rigid, idempotent complete linear category with finite natural grade projectors
and a balanced structural grading, the inputs of Theorem 13.32 are collected in
`SymmetryInput`: a braided fibre on the even neutral part with bases, and exchanged cups for the
minus simples of the second opening. With them and the structural hypotheses, the second opening
is pointed with finitely many invertible labels (`structural_finitePointedPalette`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening

universe u v uP vP w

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

/-- **The symmetry inputs** of the structural pointedness theorem Theorem 13.32: a braided
fibre on the even neutral part with a basis of each fibre, and, in the idempotent completion of
the second opening by it, an exchanged cup for every minus simple in the neutral grade. -/
structure SymmetryInput where
  /-- The braided fibre of the even neutral part (Theorem 13.32 sign change of the unitary super
  fibre, `UnitarySuperFibreStatement`). -/
  fib : D.Even T ⥤ ModuleCat.{0} ℂ
  [braided : fib.Braided]
  [additive : fib.Additive]
  [linear : fib.Linear ℂ]
  /-- A basis of each fibre. -/
  dim : D.Even T → ℕ
  basis : ∀ A, Module.Basis (Fin (dim A)) ℂ (fib.obj A)
  /-- Exchanged cups for the minus simples (Theorem 13.32, the braided assertion and the exchanged
  cup identity with sign). -/
  curl : letI : MonoidalCategory (Opened (centralImage (J)) fib) := monoidalOpened (J) fib
    letI : MonoidalPreadditive (Opened (centralImage (J)) fib) := monoidal_opened_preadditive (J) fib
    letI : MonoidalLinear ℂ (Opened (centralImage (J)) fib) := monoidal_opened_linear (J) fib
    letI : LeftRigidCategory (Opened (centralImage (J)) fib) := openedLeftRigid (J) fib
    letI : BraidedCategory (Opened (centralImage (J)) fib) :=
      braidedOpenedOfNeutral (J) fib T sectorNeutral (D.evenCenter_passage T)
    letI : MonoidalCategory (Karoubi (Opened (centralImage (J)) fib)) := IdempotentCompletion.monoidal
    letI : Linear ℂ (Karoubi (Opened (centralImage (J)) fib)) := karoubiLinear ℂ
    letI : MonoidalPreadditive (Karoubi (Opened (centralImage (J)) fib)) := karoubi_monoidal_preadditive
    letI : MonoidalLinear ℂ (Karoubi (Opened (centralImage (J)) fib)) := karoubi_monoidal_linear
    letI : LeftRigidCategory (Karoubi (Opened (centralImage (J)) fib)) := IdempotentCompletion.leftRigid
    letI : BraidedCategory (Karoubi (Opened (centralImage (J)) fib)) := IdempotentCompletion.braided
    let twist := openedKaroubiBalancedOfMonodromySum (J) fib T D sectorNeutral sectorNeutral
      sectorEven (D.evenCenter_passage T) monodromy
    ∀ X, ScalarSimple X →
      (GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (J) fib D sectorNeutral))).homogeneous X 1 →
      twist.twist.app X = -𝟙 X →
      ∃ (Y : Karoubi (Opened (centralImage (J)) fib)) (cup : 𝟙_ _ ⟶ Y ⊗ X) (cap : Y ⊗ X ⟶ 𝟙_ _),
        cup ≫ cap = 𝟙 (𝟙_ _) ∧ twist.twist.app X = selfExchangeCurl cup cap

attribute [instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

variable {D T monodromy} (S : SymmetryInput D T monodromy)

local notation "O" => Opened (centralImage (J)) S.fib
local notation "inc" => inclusion (centralImage (J)) S.fib
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance structuralPaletteInst1 : MonoidalCategory O := monoidalOpened (J) S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance structuralPaletteInst2 : MonoidalPreadditive O := monoidal_opened_preadditive (J) S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance structuralPaletteInst3 : MonoidalLinear ℂ O := monoidal_opened_linear (J) S.fib
/-- `O` is left rigid: every object has a left dual. -/
local instance structuralPaletteInst4 : LeftRigidCategory O := openedLeftRigid (J) S.fib
/-- The braiding on `O`. -/
local instance structuralPaletteInst5 : BraidedCategory O := braidedOpenedOfNeutral (J) S.fib T sectorNeutral (D.evenCenter_passage T)
/-- The monoidal structure on `K`. -/
local instance structuralPaletteInst6 : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance structuralPaletteInst7 : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance structuralPaletteInst8 : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance structuralPaletteInst9 : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance structuralPaletteInst10 : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance structuralPaletteInst11 : BraidedCategory K := IdempotentCompletion.braided

/-- **The structural pointed palette** (for Lemma 17.16): from the symmetry inputs,
faithfulness of the second opening, the square of the twist on neutral objects, live grades,
semisimplicity of the completed second opening and a covering functor, the completed second
opening has invertible simples, the grade map is onto with neutral kernel, finitely many
invertible labels (at most twice the grades), and every object of the target is finitely
resolved by the labels. -/
theorem structural_finitePointedPalette {P : Type uP} [Category.{vP} P] [Preadditive P]
    (faithful : (inc).Faithful)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0)
    (semisimple : StructuralGrading.Semisimple (C := K)) (H : O ⥤ P) [H.Additive]
    (cover : ∀ W : P, ∃ (X : O) (i : W ⟶ H.obj X) (p : H.obj X ⟶ W), i ≫ p = 𝟙 W) :
    (∀ X : K, ScalarSimple X → Nonempty (TensorInverse X)) ∧
      Function.Surjective ((GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).labelGrade
          (openedKaroubiUnit_scalarSimple (J) S.fib)) ∧
      (GradeProjectors.toStructuralGrading
        (GradeProjectors.karoubi (GradeProjectors.opened (J) S.fib D sectorNeutral))).NeutralKernel
          (openedKaroubiBalancedOfMonodromySum (J) S.fib T D sectorNeutral sectorNeutral sectorEven
            (D.evenCenter_passage T) monodromy) (openedKaroubiUnit_scalarSimple (J) S.fib) ∧
      Finite (InvertibleLabel K) ∧ Nat.card (InvertibleLabel K) ≤ 2 * Nat.card Γ ∧
      ∀ W : Karoubi P,
        FiniteResolution (fun a : InvertibleLabel K => (IdempotentCompletion.liftFunctor H).obj a.obj) W :=
  @evenFibre_finitePointedPalette C _ _ _ _ _ _ _ _ _ Γ _ _ D T S.fib _ _ _ P _ _ faithful
    sourceSquare monodromy support S.dim S.basis semisimple H _ cover S.curl

end SymPlGH.Evaluation.Symmetric
