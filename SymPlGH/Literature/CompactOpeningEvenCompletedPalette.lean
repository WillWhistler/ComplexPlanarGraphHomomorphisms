module

public import SymPlGH.Literature.CompactOpeningSelectedOrbit
public import SymPlGH.Literature.CompactOpeningEvenPointedPalette
public import SymPlGH.Literature.CompactOpeningEvenStructuralRows
public import SymPlGH.Literature.CompactOpeningFunctorMonoidal

/-!
# Selecting the compact pointed palette

Use the full even neutral block in the structural opening. Its
invertible labels act after transporting them through the central
comparison into the completed full palette, where they resolve all
projection corners.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening.GradeProjectors

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits ComplexDagger

universe u v w uP vP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] (G : GradeProjectors C Γ) (T : G.toStructuralGrading.Balanced)

variable {P : Type uP} [Category.{vP} P] [MonoidalCategory P]
  [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : G.Even T ⥤ Center P) [J'.Braided]
  (F : G.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ]

local notation "J" => GradeProjectors.evenCenter G T
local notation "IN" => centralImage (J)
local notation "IP" => centralImage J'
local notation "O" => Opened (IN) F
local notation "OP" => Opened (IP) F
local notation "K" => Karoubi O
local notation "neutral" => GradeProjectors.evenCenter_neutral G T
local notation "even" => GradeProjectors.evenCenter_even G T
local notation "pass" => GradeProjectors.evenCenter_passage G T

/-- The monoidal structure on `O`. -/
local instance strOpenedTensor : MonoidalCategory O := monoidalOpened (J) F
/-- The tensor product on `O` is additive in each variable. -/
local instance strOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive (J) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance strOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear (J) F
/-- `O` is left rigid: every object has a left dual. -/
local instance strOpenedRigid : LeftRigidCategory O := openedLeftRigid (J) F
/-- The braiding on `O`. -/
local instance strOpenedBraided : BraidedCategory O := braidedOpenedOfNeutral (J) F T (neutral) (pass)
/-- The monoidal structure on `K`. -/
local instance strCornerTensor : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance strCornerLinear : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance strCornerPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance strCornerMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance strCornerRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance strCornerBraided : BraidedCategory K := IdempotentCompletion.braided

/-- The monoidal structure on `OP`. -/
local instance fullOpenedTensor : MonoidalCategory OP := monoidalOpened J' F
/-- The tensor product on `OP` is additive in each variable. -/
local instance fullOpenedPreadditive : MonoidalPreadditive OP := monoidal_opened_preadditive J' F
/-- The tensor product on `OP` is `ℂ`-linear in each variable. -/
local instance fullOpenedLinear : MonoidalLinear ℂ OP := monoidal_opened_linear J' F
/-- The monoidal structure on `Karoubi OP`. -/
local instance fullCornerTensor : MonoidalCategory (Karoubi OP) := IdempotentCompletion.monoidal

variable (τ : centralImage J' ≅ centralImage (G.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]
  (passage : PreservesSectorPassage A (G.evenCenter T) J' τ)

local notation "H" => mapOpened (IN) (IP) A τ F
local notation "Labels" => InvertibleLabel K

variable (dP : MonoidalDagger (Opened (centralImage J') F)) (N : CStarNorm dP.toComplexDagger) [hN : N.TensorContractive]

/-- The monoidal structure on `N.Completed`. -/
local instance fullCompletedTensor : MonoidalCategory N.Completed := N.monoidalCompleted hN
/-- The tensor product on `N.Completed` is additive in each variable. -/
local instance fullCompletedPreadditive : MonoidalPreadditive N.Completed := N.monoidal_completed_preadditive
/-- The tensor product on `N.Completed` is `ℂ`-linear in each variable. -/
local instance fullCompletedLinear : MonoidalLinear ℂ N.Completed := N.monoidal_completed_linear
/-- The monoidal structure on `Karoubi N.Completed`. -/
local instance fullCompletedCornerTensor : MonoidalCategory (Karoubi N.Completed) := IdempotentCompletion.monoidal
/-- `Karoubi N.Completed` is a `ℂ`-linear category. -/
local instance fullCompletedCornerLinear : Linear ℂ (Karoubi N.Completed) := karoubiLinear ℂ
/-- The tensor product on `Karoubi N.Completed` is additive in each variable. -/
local instance fullCompletedCornerPreadditive : MonoidalPreadditive (Karoubi N.Completed) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi N.Completed` is `ℂ`-linear in each variable. -/
local instance fullCompletedCornerMonoidalLinear : MonoidalLinear ℂ (Karoubi N.Completed) := karoubi_monoidal_linear
/-- The property `projectionProperty N.dagger` contains the unit and is closed under the tensor
    product. -/
local instance fullCompletedProjectionMonoidal : (projectionProperty N.dagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (CStarNorm.monoidalDaggerCompleted dP N hN)

local notation "M" => completedProjectionNorm N
/-- The tensor product on `M` does not increase norms. -/
local instance fullProjectionNormTensor : (M).TensorContractive := completedProjectionNorm_tensorContractive dP N
/-- The monoidal structure on `(M).Completed`. -/
local instance fullProjectionCompletedTensor : MonoidalCategory (M).Completed :=
  (M).monoidalCompleted (fullProjectionNormTensor G T J' F dP N)

/-- The completed palette carries the same finite labels as the algebraic structural opening. -/
def evenCompletedPaletteLabels : PointCutLabels (M).Completed (Labels) := by
  letI := mapOpenedMonoidal A (J) J' F τ passage
  exact completedProjectionLabels dP N (openedKaroubiPaletteLabels (J) F (H))

local notation "L" => evenCompletedPaletteLabels G T A J' F τ passage dP N

variable (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y))

local notation "grades" => GradeProjectors.toStructuralGrading
  (GradeProjectors.karoubi (GradeProjectors.opened (J) F G (neutral)))
local notation "balanced" => openedKaroubiBalancedOfMonodromySum (J) F T G (neutral) (neutral) (even) (pass) monodromy

/-- The full structural even opening yields the grade bound and the
resolutions by actual invertible labels on the completed full palette. -/
theorem evenCompletedPalette_pointed [(inclusion (IN) F).Faithful]
    (sq : ∀ X, G.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (support : ∀ g, ∃ X, G.Homogeneous X g ∧ 𝟙 X ≠ 0)
    {d : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (d X)) ℂ (F.obj X))
    (dS : ComplexDagger O) (rows : ∀ X, dS.RowState X)
    (cover : ∀ W : OP, ∃ (X : O) (i : W ⟶ (H).obj X) (p : (H).obj X ⟶ W), i ≫ p = 𝟙 W)
    (curl : ∀ X, ScalarSimple X → (grades).homogeneous X 1 → (balanced).twist.app X = -𝟙 X →
      ∃ (Y : K) (cup : 𝟙_ K ⟶ Y ⊗ X) (cap : Y ⊗ X ⟶ 𝟙_ K),
        cup ≫ cap = 𝟙 (𝟙_ K) ∧ (balanced).twist.app X = selfExchangeCurl cup cap) :
    Finite (Labels) ∧ Nat.card (Labels) ≤ 2 * Nat.card Γ ∧ HasFiniteLabelResolutions (M) (L).obj := by
  have finite (X : G.Even T) : FiniteDimensional ℂ (F.obj X : Type) := Module.Finite.of_basis (B X)
  have semisimple := G.evenOpenedKaroubi_semisimple T F sq finite dS rows
  let := mapOpenedMonoidal A (J) J' F τ passage
  obtain ⟨_, _, _, hfinite, bound, resolves⟩ :=
    evenFibre_finitePointedPalette G T F sq monodromy support B semisimple (H) cover curl
  refine ⟨hfinite, bound, ?_⟩
  exact completedProjectionLabels_resolve dP N (openedKaroubiPaletteLabels (J) F (H))
    (fun X => resolves ((toKaroubi OP).obj X))

/-- Select one of the unit characters of the completed full palette.
It gives the finite groupoid with the exact closed-scalar read. -/
def selectEvenCompletedPalette
    (pointed : Finite (Labels) ∧ Nat.card (Labels) ≤ 2 * Nat.card Γ ∧
      HasFiniteLabelResolutions (M) (L).obj) (live : 𝟙 (𝟙_ OP) ≠ 0) :
    CompletedOrbitSelection (M) (Labels) :=
  selectCompletedProjectionOrbit dP N (L) pointed.1 pointed.2.2 live

end SymPlGH.CompactOpening.GradeProjectors
