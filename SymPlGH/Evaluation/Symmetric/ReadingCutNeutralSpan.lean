module

public import SymPlGH.Evaluation.Symmetric.CutUnitSpanCut
public import SymPlGH.Evaluation.Symmetric.ReadingCutUnitSpan
public import SymPlGH.Evaluation.Symmetric.FermionSelectionCut

/-!
# Central spanning points and arrows of a neutral sector at the pointed cut category

See Lemma 17.16. For a family of transparent half-braidings of the objects of grade one of the structural
category, natural, monoidal and inverting the passages of the plus part, the image of a neutral object resolved by the
unit and a neutral fermion label has, at the pointed cut category with the monoidal structure of the reading at the
cut, points spanned by points central for the half-braiding of the unit and `readingCutHB`
(`readingCut_unitSpan_of_neutralFermion`), and arrows from a braided cut fermion spanned by arrows central for its
half-braiding and `readingCutHB` (`readingCut_fermionSpan_of_neutralFermion`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces

variable {C : Type} [Category.{0} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsIdempotentComplete C]
  {Γ : Type} [CommGroup Γ] [Fintype Γ] {D : GradeProjectors C Γ} {T : D.toStructuralGrading.Balanced}
  {monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
    ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y)}
  (Ssym : SymmetryInput D T monodromy)

variable {P : Type} [Category.{0} P] [MonoidalCategory P] [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P]
  [MonoidalLinear ℂ P] (A : C ⥤ P) [A.Monoidal] [A.Additive] [A.Linear ℂ]
  (J' : D.Even T ⥤ Center P) [J'.Braided]
  (τ : centralImage J' ≅ centralImage (D.evenCenter T) ⋙ A) [NatTrans.IsMonoidal τ.hom]

attribute [local instance] readingCutOpenedMonoidal readingCutOpenedPreadditive readingCutOpenedLinear
  readingCutInclusion
attribute [local instance] readingCutCompletedMonoidal readingCutCompletedPreadditive readingCutCompletedLinear
  readingCutToCompleted readingCutNKaroubiLinear readingCutNKaroubiMonoidal readingCutNKaroubiPreadditive
  readingCutNKaroubiMonoidalLinear readingCutProjectionMonoidal readingCutProjectionIncl
  readingCutDCProjectionMonoidal readingCutProjectionContractive readingCutProjectionCompleted
  readingCutProjectionCompletedPreadditive readingCutProjectionCompletedLinear readingCutProjectionToCompleted
attribute [local instance] gradeSplitInst1 gradeSplitInst2 gradeSplitInst3 gradeSplitInst4 gradeSplitInst5
  gradeSplitInst6 gradeSplitInst7 gradeSplitInst8 gradeSplitInst9 gradeSplitInst10 gradeSplitInst11

variable {dE : MonoidalDagger (D.Even T)} {pD : MonoidalDagger P}
  (Kf : DaggerFibre dE pD (centralImage J') Ssym.fib)
  (passageUnitary : ∀ (X : D.Even T) (Y : P), pD.adjoint (centralPassage J' X Y).hom = (centralPassage J' X Y).inv)
  (N : CStarNorm (daggerMonoidalOpened Kf passageUnitary).toComplexDagger) [hN : N.TensorContractive]


variable {Ab : Type} [Group Ab] (S : CompletedOrbitSelection (completedProjectionNorm N) Ab)

attribute [local instance] readingCutResolves readingCutCongruence readingCutQuotientMonoidal
  readingCutQuotientProjection readingCutQuotientPreadditive readingCutQuotientLinear readingCutKaroubiMonoidal
  readingCutKaroubiLinear readingCutKaroubiPreadditive readingCutKaroubiMonoidalLinear
  readingCutCutProjectionMonoidal readingCutCutIncl paletteOrbitCutMonoidal

set_option quotPrecheck false in
local notation "OCt" => OrbitCut (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj S.labels.inverse
  S.labels.unitIso S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "OCd" => orbitCutDagger (completedProjectionNorm N) S.dagger S.dagger_eq S.labels.obj
  S.labels.inverse S.labels.unitIso S.labels.tensorIso S.point

set_option quotPrecheck false in
local notation "Hs" => mapOpened (centralImage (D.evenCenter T)) (centralImage J') A τ Ssym.fib

variable (passage : PreservesSectorPassage A (D.evenCenter T) J' τ)
  (hb : ∀ X : C, D.Homogeneous X 1 → HalfBraiding (A.obj X))
  (transparent : ∀ X hX B, (centralPassage J' B (A.obj X)).inv = ((hb X hX).β ((centralImage J').obj B)).hom)
  (hmap : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (s : X ⟶ X') (U : P),
    (A.map s ▷ U) ≫ ((hb X' hX').β U).hom = ((hb X hX).β U).hom ≫ (U ◁ A.map s))
  (hμ : ∀ {X X' : C} (hX : D.Homogeneous X 1) (hX' : D.Homogeneous X' 1) (hXX' : D.Homogeneous (X ⊗ X') 1)
    (U : P), (Functor.LaxMonoidal.μ A X X' ▷ U) ≫ ((hb (X ⊗ X') hXX').β U).hom =
      ((Center.tensorObj ⟨A.obj X, hb X hX⟩ ⟨A.obj X', hb X' hX'⟩).2.β U).hom ≫
        (U ◁ Functor.LaxMonoidal.μ A X X'))
  (hτ : ∀ (B : D.Even T) (U : P), (τ.hom.app B ▷ U) ≫ ((hb B.obj B.property.1).β U).hom =
    (centralPassage J' B U).hom ≫ (U ◁ τ.hom.app B))
  (hold : ∀ X hX, ((hb X hX).β (A.obj X)).hom = Functor.LaxMonoidal.μ A X X ≫ A.map (β_ X X).hom ≫
    Functor.OplaxMonoidal.δ A X X)
  (hUnit : D.Homogeneous (𝟙_ C) 1)
  (hη : ∀ U : P, (Functor.OplaxMonoidal.η A ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv =
    ((hb (𝟙_ C) hUnit).β U).hom ≫ (U ◁ Functor.OplaxMonoidal.η A))

include passage hmap hμ hτ hold hη in
/-- **The points of the image of a neutral object at the pointed cut category are spanned by central points**
(Section 17), when the object is resolved by the unit and a neutral fermion label: points central for the
half-braiding of the unit and `readingCutHB`, with endomorphisms of the unit as coefficients. -/
theorem readingCut_unitSpan_of_neutralFermion
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl) {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then fl.obj else
        𝟙_ (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
      ((toKaroubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)).obj
        ((inclusion (centralImage (D.evenCenter T)) Ssym.fib).obj V))) :
    ∃ (n : ℕ) (u : Fin n → (𝟙_ (OCt) ⟶ (paletteOrbitCut Kf passageUnitary N S).obj (A.obj V))),
      (∀ l, CentralHom unitHB (readingCutHB Kf passageUnitary N S (hb V hV) (transparent V hV)) (u l)) ∧
      ∀ x : 𝟙_ (OCt) ⟶ (paletteOrbitCut Kf passageUnitary N S).obj (A.obj V),
        ∃ w : Fin n → (𝟙_ (OCt) ⟶ 𝟙_ (OCt)), x = ∑ l, w l ≫ u l := by
  have hs := cutUnit_span_of_neutralFermion (dE := dE) (pD := pD) D T Ssym.fib A J' τ passage Kf passageUnitary N hb
    transparent hmap hμ hτ (openedKaroubiUnit_scalarSimple (D.evenCenter T) Ssym.fib) fl hf hold hUnit hη hV r
  exact readingCut_unitSpan Kf passageUnitary N S (hb V hV) (transparent V hV) hs

set_option maxHeartbeats 300000 in
include passage hmap hμ hτ hold hη in
/-- **The arrows from a braided cut fermion to the image of a neutral object at the pointed cut category are spanned
by central arrows** (Section 17), when the object is resolved by the unit and a neutral fermion label
whose image is the object of the cut fermion: a cut fermion on the same object with a fermion half-braiding for its
square, and arrows central for it and `readingCutHB` spanning all arrows over the endomorphisms of the fermion. -/
theorem readingCut_fermionSpan_of_neutralFermion
    (squares : ∀ {X Y : (completedProjectionNorm N).Completed} (f : X ⟶ Y),
      ∃ g : X ⟶ X, f ≫ (completedProjectionNorm N).dagger.adjoint f = g ≫ (completedProjectionNorm N).dagger.adjoint g)
    (fl : InvertibleLabel (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
    (hf : NeutralFermionLabel Ssym fl)
    (hbu : ∀ X hX U, pD.adjoint ((hb X hX).β U).hom = ((hb X hX).β U).inv)
    (cf : CutFermion S squares)
    (hcf : cf.obj = orbitCompletedCut S ((completedProjectionFunctor (daggerMonoidalOpened Kf passageUnitary) N).obj
      ((IdempotentCompletion.liftFunctor (Hs)).obj fl.obj)))
    {V : C} (hV : D.Homogeneous V 1)
    (r : FiniteResolution (fun b : Bool => if b then fl.obj else
        𝟙_ (Karoubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)))
      ((toKaroubi (Opened (centralImage (D.evenCenter T)) Ssym.fib)).obj
        ((inclusion (centralImage (D.evenCenter T)) Ssym.fib).obj V))) :
    ∃ (cf' : CutFermion S squares) (_ : cf'.obj = cf.obj) (B : FermionBraiding (OCd) cf'.obj cf'.square) (n : ℕ)
      (v : Fin n → (cf'.obj ⟶ (paletteOrbitCut Kf passageUnitary N S).obj (A.obj V))),
      (∀ l, CentralHom B.toHalfBraiding (readingCutHB Kf passageUnitary N S (hb V hV) (transparent V hV)) (v l)) ∧
      ∀ y : cf'.obj ⟶ (paletteOrbitCut Kf passageUnitary N S).obj (A.obj V),
        ∃ w : Fin n → (cf'.obj ⟶ cf'.obj), y = ∑ l, w l ≫ v l := by
  have hTZ := cutRes_transparentScalars D T Ssym.fib J' Kf passageUnitary N S
  have hs := exists_cutFermionBraiding_central_of_neutralFermion (dE := dE) (pD := pD) D T Ssym.fib A J' τ passage
    Kf passageUnitary N S hb transparent hmap hμ hτ ⟨squares⟩ hTZ
    (openedKaroubiUnit_scalarSimple (D.evenCenter T) Ssym.fib) fl hf hold hbu hUnit hη cf hcf hV r
  obtain ⟨cf', hobj, B, n, e, hc, hsp⟩ := hs
  have hall := readingCut_fermionSpan Kf passageUnitary N S (Z := A.obj V) (hobj.trans hcf) e hsp
  exact ⟨cf', hobj, B, n, e, hc, hall⟩

end SymPlGH.Evaluation.Symmetric
