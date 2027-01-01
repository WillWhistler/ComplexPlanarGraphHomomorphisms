module

public import SymPlGH.Core.IdempotentCompletionFunctorMonoidal
public import SymPlGH.Literature.CompactOpeningStructuralCoendCompletion
public import SymPlGH.Literature.CompactOpeningNeutralComparison
public import SymPlGH.Literature.CompactOpeningStructuralLabelFunctor
public import SymPlGH.Literature.CompactOpeningPointCutGroupoid

/-!
# Pointedness of the completed structural coend and its palette

The actual coend gradings and the neutral curl comparison determine the
finite invertible label group. A palette retract cover before idempotent
splitting gives resolutions of all corners after splitting.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents

universe uS vS uC vC uP vP w

section KaroubiCover

variable {C : Type uC} [Category.{vC} C] {P : Type uP} [Category.{vP} P] (H : C ⥤ P)

/-- The lift of an additive functor applies it additively to the supported arrows. -/
theorem karoubi_lift_additive [Preadditive C] [Preadditive P] [H.Additive] :
    (IdempotentCompletion.liftFunctor H).Additive where
  map_add := by
    intro X Y f g
    apply Karoubi.hom_ext
    exact H.map_add

/-- A cover by retracts of functor images also covers all idempotent corners. -/
theorem karoubiLift_retractCover
    (cover : ∀ W : P, ∃ (X : C) (i : W ⟶ H.obj X) (p : H.obj X ⟶ W), i ≫ p = 𝟙 W)
    (W : Karoubi P) : ∃ (X : Karoubi C) (i : W ⟶ (IdempotentCompletion.liftFunctor H).obj X)
      (p : (IdempotentCompletion.liftFunctor H).obj X ⟶ W), i ≫ p = 𝟙 W := by
  obtain ⟨X, i, p, split⟩ := cover W.X
  let A := (toKaroubi C).obj X
  let e : (IdempotentCompletion.liftFunctor H).obj A ≅ (toKaroubi P).obj (H.obj X) :=
    ((functorExtension₂CompWhiskeringLeftToKaroubiIso C P).app H).app X
  refine ⟨A, W.decompId_i ≫ (toKaroubi P).map i ≫ e.inv,
    e.hom ≫ (toKaroubi P).map p ≫ W.decompId_p, ?_⟩
  calc
    _ = W.decompId_i ≫ ((toKaroubi P).map i ≫ (toKaroubi P).map p) ≫ W.decompId_p := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = 𝟙 W := by
      rw [← (toKaroubi P).map_comp, split, (toKaroubi P).map_id]
      change W.decompId_i ≫ 𝟙 (W.X : Karoubi P) ≫ W.decompId_p = 𝟙 W
      rw [Category.id_comp, ← Karoubi.decompId]

end KaroubiCover

section AlgebraicOpening

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [LeftRigidCategory C]
variable (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

local notation "IC" => centralImage J
local notation "O" => Opened IC F
local notation "inc" => inclusion IC F
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance pointedAssemblyOpenedMonoidal : MonoidalCategory O := monoidalOpened J F
/-- The tensor product on `O` is additive in each variable. -/
local instance pointedAssemblyOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive J F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance pointedAssemblyOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear J F
/-- `O` is left rigid: every object has a left dual. -/
local instance pointedAssemblyOpenedLeftRigid : LeftRigidCategory O := openedLeftRigid J F
/-- The monoidal structure on `K`. -/
local instance pointedAssemblyKaroubiMonoidal : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance pointedAssemblyKaroubiLinear : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance pointedAssemblyKaroubiPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance pointedAssemblyKaroubiMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance pointedAssemblyKaroubiLeftRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid

variable {Γ : Type w} [Group Γ] [Fintype Γ] {G : StructuralGrading C Γ}
variable {P : Type uP} [Category.{vP} P] [Preadditive P]

/-- The actual structural opening gives the finite pointed palette of
Lemma 17.16 from even unit copies and the normalized neutral curl. -/
theorem openedKaroubi_finitePointedPalette (T : G.Balanced) (D : GradeProjectors C Γ)
    (neutral : ∀ A : S, G.homogeneous ((IC).obj A) 1)
    (sectorNeutral : ∀ A : S, D.Homogeneous ((IC).obj A) 1)
    (even : ∀ A : S, T.twist.app ((IC).obj A) = 𝟙 _)
    (passage : ∀ A Z, (centralPassage J A Z).hom = (β_ ((IC).obj A) Z).hom)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))
    [(inc).Faithful] (support : ∀ g, ∃ X, D.Homogeneous X g ∧ 𝟙 X ≠ 0)
    (unit : ScalarSimple (𝟙_ K)) (semisimple : StructuralGrading.Semisimple (C := K))
    (H : O ⥤ P) [H.Additive]
    (cover : ∀ W : P, ∃ (X : O) (i : W ⟶ H.obj X) (p : H.obj X ⟶ W), i ≫ p = 𝟙 W) :
    letI := braidedOpenedOfNeutral J F T neutral passage
    letI := IdempotentCompletion.braided (C := O)
    let grades := (D.opened J F sectorNeutral).karoubi.toStructuralGrading
    let twist := openedKaroubiBalancedOfMonodromySum J F T D neutral sectorNeutral even passage monodromy
    (∀ X, grades.homogeneous X 1 → twist.twist.app X = 𝟙 X → ∃ n, Nonempty (UnitCopies X n)) →
    (∀ X, grades.homogeneous X 1 → twist.twist.app X ≫ twist.twist.app X = 𝟙 X) →
    (∀ X, ScalarSimple X → grades.homogeneous X 1 → twist.twist.app X = -𝟙 X →
      ∃ (Y : K) (cup : 𝟙_ K ⟶ Y ⊗ X) (cap : Y ⊗ X ⟶ 𝟙_ K),
        cup ≫ cap = 𝟙 (𝟙_ K) ∧ twist.twist.app X = selfExchangeCurl cup cap) →
    (∀ X : K, ScalarSimple X → Nonempty (TensorInverse X)) ∧
      Function.Surjective (grades.labelGrade unit) ∧ grades.NeutralKernel twist unit ∧
      Finite (InvertibleLabel K) ∧ Nat.card (InvertibleLabel K) ≤ 2 * Nat.card Γ ∧
      ∀ W : Karoubi P,
        FiniteResolution (fun a : InvertibleLabel K => (IdempotentCompletion.liftFunctor H).obj a.obj) W := by
  let _ := braidedOpenedOfNeutral J F T neutral passage
  let _ := IdempotentCompletion.braided (C := O)
  intro grades twist copies square curl
  let _ := karoubi_lift_additive H
  have normal := grades.neutralNormalForm_of_curl twist unit copies semisimple square curl
  exact grades.finitePointedPalette normal unit semisimple
    (D.openedKaroubi_support J F sectorNeutral support) (IdempotentCompletion.liftFunctor H)
    (karoubiLift_retractCover H cover)

omit [Preadditive P] [BraidedCategory C] [LeftRigidCategory C] in
/-- A strong monoidal palette comparison transports the actual structural
label representatives together with the unit, product and inverse isomorphisms. -/
def openedKaroubiPaletteLabels [MonoidalCategory P] (H : O ⥤ P) [H.Monoidal] :
    letI := IdempotentCompletion.monoidal (C := P)
    PointCutLabels (Karoubi P) (InvertibleLabel K) := by
  letI := IdempotentCompletion.monoidal (C := P)
  letI := IdempotentCompletion.liftFunctorMonoidal H
  let H' := IdempotentCompletion.liftFunctor H
  exact
    { obj := fun a => H'.obj a.obj
      inverse := fun a => a.inverse.map H'
      unitIso := InvertibleLabel.mappedUnitIso H'
      tensorIso := InvertibleLabel.mappedTensorIso H' }

end AlgebraicOpening
end SymPlGH.CompactOpening
