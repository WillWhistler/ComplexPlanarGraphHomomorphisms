module

public import SymPlGH.Evaluation.Ordinary.Palette.StructuralStandardCup
public import SymPlGH.Evaluation.Symmetric.ReadingSteps

/-!
# Cups of the structural category in the projection objects of the second opening

Lemma 17.16. An object `V` of the structural category gives
the projection object of its identity in the second opening (`sourceObj`), and a cup `ω : 1 → V ⊗ V` gives the cup
of its trivial-sector representative (`sourceCup`). The opening keeps the coherence maps, the braiding and the
dagger of the structural category on trivial-sector representatives, so the curl of the cup of the representative
is the representative of the curl (`source_mixedCurl`, `sourceCup_curl`), unitary when the curl in the structural
category is (`sourceCup_curl_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.CompactOpening.GradeProjectors SymPlGH.Evaluation.Symmetric
open SymPlGH.NeutralReconstruction SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Fibres
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped Matrix

universe u v w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [LeftRigidCategory C] [IsIdempotentComplete C]
  {Γ : Type w} [CommGroup Γ] [Fintype Γ] {G : GradeProjectors C Γ} {T : G.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((G.projection a).app X ⊗ₘ (G.projection b).app Y)}
  (S : SymmetryInput G T monodromy) (d : MonoidalDagger C)

attribute [local instance] SymmetryInput.braided SymmetryInput.additive SymmetryInput.linear

local notation "J" => GradeProjectors.evenCenter G T
local notation "IN" => centralImage (GradeProjectors.evenCenter G T)
local notation "O" => Opened (centralImage (GradeProjectors.evenCenter G T)) S.fib

variable [S.fib.Faithful] {m : G.Even T → ℕ} (B : ∀ X, Module.Basis (Fin (m X)) ℂ (S.fib.obj X))
  (fibreAdjoint : ∀ {X Y : G.Even T} (f : X ⟶ Y),
    physicalMapRead S.fib (B Y) (B X) ((G.evenDagger T d).adjoint f) = (physicalMapRead S.fib (B X) (B Y) f)ᴴ)
  (fibreTensor : ∀ X Y, (tensoratorMatrix S.fib B X Y)ᴴ * tensoratorMatrix S.fib B X Y = 1)
  (fibreUnit : ∀ v : S.fib.obj (𝟙_ (G.Even T)), (η S.fib v : ℂ) =
    star ((B (𝟙_ (G.Even T))).equivFun (ε S.fib (1 : ℂ))) ⬝ᵥ (B (𝟙_ (G.Even T))).equivFun v)
  (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)

/-- The monoidal structure on `O`. -/
local instance sourceCupOpenedMonoidal : MonoidalCategory O := monoidalOpened J S.fib
/-- The tensor product on `O` is additive in each variable. -/
local instance sourceCupOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J S.fib
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance sourceCupOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J S.fib
/-- The braiding on `O`. -/
local instance sourceCupOpenedBraided : BraidedCategory O :=
  braidedOpenedOfNeutral J S.fib T (GradeProjectors.evenCenter_neutral G T) (G.evenCenter_passage T)
/-- The monoidal structure on `Karoubi O`. -/
local instance sourceCupKaroubiMonoidal : MonoidalCategory (Karoubi O) := IdempotentCompletion.monoidal
/-- `Karoubi O` is a `ℂ`-linear category. -/
local instance sourceCupKaroubiLinear : Linear ℂ (Karoubi O) := karoubiLinear ℂ
/-- The tensor product on `Karoubi O` is additive in each variable. -/
local instance sourceCupKaroubiMonoidalPreadditive : MonoidalPreadditive (Karoubi O) :=
  karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi O` is `ℂ`-linear in each variable. -/
local instance sourceCupKaroubiMonoidalLinear : MonoidalLinear ℂ (Karoubi O) := karoubi_monoidal_linear
/-- The braiding on `Karoubi O`. -/
local instance sourceCupKaroubiBraided : BraidedCategory (Karoubi O) := IdempotentCompletion.braided

local notation "dO" => structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding
local notation "KP" => DaggerKaroubi (MonoidalDagger.toComplexDagger
  (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding))
local notation "dP" => DaggerKaroubi.monoidalDagger
  (structuralOpenedDagger S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding)
local notation "Λ" => InvertibleLabel (Karoubi (Opened (centralImage (GradeProjectors.evenCenter G T)) S.fib))

/-- **The curl of trivial-sector representatives is the representative of the curl**: the opening keeps the
coherence maps and the braiding of the structural category on representatives. -/
theorem source_mixedCurl {X Y Z : C} (x : 𝟙_ C ⟶ Y ⊗ Z) (y : X ⊗ Z ⟶ 𝟙_ C) :
    mixedCurl (C := O) ((inclusion IN S.fib).map x) ((inclusion IN S.fib).map y) =
      (inclusion IN S.fib).map (mixedCurl x y) := by
  change comp (source (I := IN) (F := S.fib) (ρ_ X).inv) (comp (leftWhisker J X (source x))
      (comp (source (α_ X Y Z).inv) (comp (rightWhisker Z (source (β_ X Y).hom))
        (comp (source (α_ Y X Z).hom) (comp (leftWhisker J Y (source y)) (source (ρ_ Y).hom)))))) =
    source (mixedCurl x y)
  simp only [leftWhisker_source, rightWhisker_source, source_comp]
  rfl

/-- **The cup of a map of the opening** among the projection objects with identity projections. -/
def openedCup {V : O} (x : 𝟙_ O ⟶ V ⊗ V) :
    𝟙_ KP ⟶ (projectionIncl dO).obj V ⊗ (projectionIncl dO).obj V :=
  ObjectProperty.homMk ⟨x, by
    change 𝟙 (𝟙_ O) ≫ x ≫ (𝟙 V ⊗ₘ 𝟙 V) = x
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]⟩

/-- **The curl of the cup of a map of the opening is its curl**, on the underlying objects. -/
theorem openedCup_curl {V : O} (x : 𝟙_ O ⟶ V ⊗ V) :
    DaggerKaroubi.underlying _ (mixedCurl (openedCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding x)
      ((dP).adjoint (openedCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding x))) =
      mixedCurl x ((dO).adjoint x) := by
  change (𝟙 V ≫ (ρ_ V).inv) ≫ (𝟙 V ⊗ₘ x) ≫ ((𝟙 V ⊗ₘ (𝟙 V ⊗ₘ 𝟙 V)) ≫ (α_ V V V).inv) ≫
      (((𝟙 V ⊗ₘ 𝟙 V) ≫ (β_ V V).hom) ⊗ₘ 𝟙 V) ≫ (((𝟙 V ⊗ₘ 𝟙 V) ⊗ₘ 𝟙 V) ≫ (α_ V V V).hom) ≫
      (𝟙 V ⊗ₘ (dO).adjoint x) ≫ ((𝟙 V ⊗ₘ 𝟙 (𝟙_ O)) ≫ (ρ_ V).hom) = _
  simp only [Category.id_comp, id_tensorHom, tensorHom_id, id_whiskerRight]
  rfl

/-- **The projection object of an object of the structural category**: its trivial-sector representative with the
identity projection. -/
abbrev sourceObj (X : C) : KP := (projectionIncl dO).obj ((inclusion IN S.fib).obj X)

/-- **The cup of a trivial-sector representative** in the projection objects. -/
def sourceCup {V : C} (ω : 𝟙_ C ⟶ V ⊗ V) :
    𝟙_ KP ⟶ sourceObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V ⊗
      sourceObj S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding V :=
  openedCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding (V := (inclusion IN S.fib).obj V)
    ((inclusion IN S.fib).map ω)

/-- **The curl of the cup of a representative is the representative of the curl**, on the underlying objects. -/
theorem sourceCup_curl {V : C} (ω : 𝟙_ C ⟶ V ⊗ V) :
    DaggerKaroubi.underlying _ (mixedCurl (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
      ((dP).adjoint (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω))) =
      (inclusion IN S.fib).map (mixedCurl ω (d.adjoint ω)) := by
  have hadj : (dO).adjoint ((inclusion IN S.fib).map ω) = (inclusion IN S.fib).map (d.adjoint ω) :=
    (GradeProjectors.evenDaggerFibre G T d S.fib B fibreAdjoint fibreTensor fibreUnit).daggerOpened_source ω
  refine (openedCup_curl S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding (V := (inclusion IN S.fib).obj V)
    ((inclusion IN S.fib).map ω)).trans ?_
  erw [hadj]
  exact source_mixedCurl S ω (d.adjoint ω)

/-- **The curl of the cup of a representative is unitary** when the curl of the cup is unitary in the structural
category. -/
theorem sourceCup_curl_unitary {V : C} (ω : 𝟙_ C ⟶ V ⊗ V)
    (hθ : mixedCurl ω (d.adjoint ω) ≫ d.adjoint (mixedCurl ω (d.adjoint ω)) = 𝟙 V) :
    mixedCurl (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
        ((dP).adjoint (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)) ≫
      (dP).adjoint (mixedCurl (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
        ((dP).adjoint (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω))) = 𝟙 _ := by
  apply DaggerKaroubi.underlying_injective
  have h1 := sourceCup_curl S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω
  have h2 : (dO).adjoint ((inclusion IN S.fib).map (mixedCurl ω (d.adjoint ω))) =
      (inclusion IN S.fib).map (d.adjoint (mixedCurl ω (d.adjoint ω))) :=
    (GradeProjectors.evenDaggerFibre G T d S.fib B fibreAdjoint fibreTensor fibreUnit).daggerOpened_source _
  have h3 : (inclusion IN S.fib).map (mixedCurl ω (d.adjoint ω)) ≫
      (inclusion IN S.fib).map (d.adjoint (mixedCurl ω (d.adjoint ω))) = 𝟙 _ := by
    rw [← (inclusion IN S.fib).map_comp, hθ]
    exact (inclusion IN S.fib).map_id _
  change DaggerKaroubi.underlying _ (mixedCurl (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω)
      ((dP).adjoint (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω))) ≫
    (dO).adjoint (DaggerKaroubi.underlying _ (mixedCurl (sourceCup S d B fibreAdjoint fibreTensor fibreUnit
      unitaryBraiding ω) ((dP).adjoint (sourceCup S d B fibreAdjoint fibreTensor fibreUnit unitaryBraiding ω))))
      = 𝟙 _
  erw [h1, h2]
  exact h3

end SymPlGH.Evaluation.Ordinary.Palette
