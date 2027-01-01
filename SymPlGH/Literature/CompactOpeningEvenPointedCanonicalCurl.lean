module

public import SymPlGH.Literature.CompactOpeningEvenPointedPalette
public import SymPlGH.Literature.CompactOpeningRightCurlMate

/-! # The canonical neutral curl supplies the pointed palette's odd comparison -/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe u v w uP vP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C] [IsIdempotentComplete C]
variable {Γ : Type w} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ) (T : D.toStructuralGrading.Balanced)

local notation "E" => GradeProjectors.Even D T
local notation "J₀" => GradeProjectors.evenCenter D T
local notation "neutral" => GradeProjectors.evenCenter_neutral D T
local notation "even" => GradeProjectors.evenCenter_even D T
local notation "passage" => GradeProjectors.evenCenter_passage D T

variable (F : D.Even T ⥤ ModuleCat.{0} ℂ) [F.Braided] [F.Additive] [F.Linear ℂ]

local notation "O" => Opened (centralImage (J₀)) F
local notation "inc" => inclusion (centralImage (J₀)) F
local notation "K" => Karoubi O

/-- The monoidal structure on `O`. -/
local instance canonicalCurlOpenedMonoidal : MonoidalCategory O := monoidalOpened (J₀) F
/-- The tensor product on `O` is additive in each variable. -/
local instance canonicalCurlOpenedPreadditive : MonoidalPreadditive O := monoidal_opened_preadditive (J₀) F
/-- The tensor product on `O` is `ℂ`-linear in each variable. -/
local instance canonicalCurlOpenedLinear : MonoidalLinear ℂ O := monoidal_opened_linear (J₀) F
/-- `O` is left rigid: every object has a left dual. -/
local instance canonicalCurlOpenedLeftRigid : LeftRigidCategory O := openedLeftRigid (J₀) F
/-- The braiding on `O`. -/
local instance canonicalCurlOpenedBraided : BraidedCategory O := braidedOpenedOfNeutral (J₀) F T neutral passage
/-- The monoidal structure on `K`. -/
local instance canonicalCurlKaroubiMonoidal : MonoidalCategory K := IdempotentCompletion.monoidal
/-- `K` is a `ℂ`-linear category. -/
local instance canonicalCurlKaroubiLinear : Linear ℂ K := karoubiLinear ℂ
/-- The tensor product on `K` is additive in each variable. -/
local instance canonicalCurlKaroubiPreadditive : MonoidalPreadditive K := karoubi_monoidal_preadditive
/-- The tensor product on `K` is `ℂ`-linear in each variable. -/
local instance canonicalCurlKaroubiMonoidalLinear : MonoidalLinear ℂ K := karoubi_monoidal_linear
/-- `K` is left rigid: every object has a left dual. -/
local instance canonicalCurlKaroubiLeftRigid : LeftRigidCategory K := IdempotentCompletion.leftRigid
/-- The braiding on `K`. -/
local instance canonicalCurlKaroubiBraided : BraidedCategory K := IdempotentCompletion.braided

local notation "grades" => GradeProjectors.toStructuralGrading
  (GradeProjectors.karoubi (GradeProjectors.opened (J₀) F D neutral))
local notation "openedTwist" => openedBalancedTwist (J₀) F T neutral even

omit [F.Additive] [F.Linear ℂ] in
/-- An opened neutral corner is isomorphic to a corner over an actual neutral source object. -/
theorem openedNeutralCorner_exists_iso (Q : K) (hQ : (grades).homogeneous Q 1) :
    ∃ R : K, D.Homogeneous (show C from R.X) 1 ∧ Nonempty (Q ≅ R) := by
  let X : C := Q.X
  let S := (D.exists_split X).some
  let Y : O := (inc).obj (S.obj 1)
  let i : Y ⟶ Q.X := (inc).map (S.into 1)
  let r : Q.X ⟶ Y := (inc).map (S.out 1)
  let f : Q.X ⟶ Y := Q.p ≫ r
  let g : Y ⟶ Q.X := i ≫ Q.p
  let p : Q.X ⟶ Q.X := (inc).map ((D.projection 1).app X)
  have form : r ≫ i = p := ((inc).map_comp (S.out 1) (S.into 1)).symm.trans (congrArg (inc).map (S.read 1))
  have absorb : Q.p ≫ p = Q.p := D.openedCorner_absorbs_neutral (J₀) F neutral Q hQ
  have pf : Q.p ≫ f = f := by
    change Q.p ≫ Q.p ≫ r = Q.p ≫ r
    rw [Q.idem_assoc]
  have gp : g ≫ Q.p = g := by
    change (i ≫ Q.p) ≫ Q.p = i ≫ Q.p
    rw [Category.assoc, Q.idem]
  have fg : f ≫ g = Q.p := by
    change (Q.p ≫ r) ≫ i ≫ Q.p = Q.p
    rw [Category.assoc, ← Category.assoc r i, form, ← Category.assoc Q.p, absorb, Q.idem]
  let q : Y ⟶ Y := g ≫ f
  have fq : f ≫ q = f := by
    change f ≫ g ≫ f = f
    rw [← Category.assoc, fg, pf]
  have qg : q ≫ g = g := by
    change (g ≫ f) ≫ g = g
    rw [Category.assoc, fg, gp]
  have qi : q ≫ q = q := by
    change (g ≫ f) ≫ q = g ≫ f
    rw [Category.assoc, fq]
  let R : K := ⟨Y, q, qi⟩
  refine ⟨R, S.homogeneous 1, ⟨{
    hom := ⟨f, by change Q.p ≫ f ≫ q = f; rw [fq, pf]⟩
    inv := ⟨g, by change q ≫ g ≫ Q.p = g; rw [gp, qg]⟩
    hom_inv_id := Karoubi.hom_ext _ _ fg
    inv_hom_id := Karoubi.hom_ext _ _ rfl }⟩⟩

section Canonical

variable [RightRigidCategory C]

/-- `O` is right rigid: every object has a right dual. -/
local instance canonicalCurlOpenedRightRigid : RightRigidCategory O := openedRightRigid (J₀) F

omit [F.Additive] [F.Linear ℂ] in
/-- The original dagger right curl, when identified with the source twist, is the
same canonical curl in the structural coend with its transported right coevaluation. -/
theorem opened_rightCurl_eq_of_source (dC : ComplexDagger C) (dO : MonoidalDagger O)
    (preserves : ∀ {A B : C} (f : A ⟶ B), dO.adjoint ((inc).map f) = (inc).map (dC.adjoint f))
    {X : C} (canonical : T.twist.app X = rightTensorCurl (η_ X (Xᘁ)) (dC.adjoint (η_ X (Xᘁ))) (β_ X X).hom) :
    (openedTwist).app ((inc).obj X) = rightTensorCurl
      (η_ ((inc).obj X) (((inc).obj X)ᘁ)) (dO.adjoint (η_ ((inc).obj X) (((inc).obj X)ᘁ)))
      (β_ ((inc).obj X) ((inc).obj X)).hom := by
  let _ := inclusionMonoidal (J₀) F
  let cup := η_ X (Xᘁ)
  let u : 𝟙_ O ⟶ (inc).obj X ⊗ ((inc).obj X)ᘁ := (inc).map cup
  let v : (inc).obj X ⊗ ((inc).obj X)ᘁ ⟶ 𝟙_ O := (inc).map (dC.adjoint cup)
  let c := (β_ ((inc).obj X) ((inc).obj X)).hom
  have mapped := (congrArg (inc).map canonical).trans (map_rightTensorCurl (inc) cup (dC.adjoint cup) (β_ X X).hom)
  change (openedTwist).app ((inc).obj X) = rightTensorCurl
    (𝟙 _ ≫ u ≫ 𝟙 _) (𝟙 _ ≫ v ≫ 𝟙 _) (𝟙 _ ≫ c ≫ 𝟙 _) at mapped
  have read : (openedTwist).app ((inc).obj X) = rightTensorCurl u v c := by
    simpa only [Category.id_comp, Category.comp_id] using mapped
  have cupRead : η_ ((inc).obj X) (((inc).obj X)ᘁ) = u := by
    change 𝟙 _ ≫ u ≫ 𝟙 _ = u
    rw [Category.id_comp, Category.comp_id]
  have capRead : dO.adjoint u = v := preserves cup
  simpa only [cupRead, capRead] using read

/-- The normalized odd-curl premise of the finite pointed palette follows from
the canonical right curl and self-adjoint projection representatives.
The projection comparison is required to keep the same underlying object. -/
theorem evenFibre_normalizedOddCurl_of_canonical
    (dO : MonoidalDagger O) (row : dO.toComplexDagger.RowState (𝟙_ O))
    (projections : ∀ Q : K, ∃ P : K, P.X = Q.X ∧ dO.adjoint P.p = P.p ∧ Nonempty (Q ≅ P))
    (canonical : ∀ X : C, D.Homogeneous X 1 → (openedTwist).app ((inc).obj X) = rightTensorCurl
      (η_ ((inc).obj X) (((inc).obj X)ᘁ)) (dO.adjoint (η_ ((inc).obj X) (((inc).obj X)ᘁ)))
      (β_ ((inc).obj X) ((inc).obj X)).hom)
    (sourceSquare : ∀ X, D.Homogeneous X 1 → T.twist.app X ≫ T.twist.app X = 𝟙 X)
    (monodromy : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom =
      ∑ a, ∑ b, T.phase a b • ((D.projection a).app X ⊗ₘ (D.projection b).app Y))
    {d : E → ℕ} (B : ∀ A, Module.Basis (Fin (d A)) ℂ (F.obj A))
    (semisimple : StructuralGrading.Semisimple (C := K)) :
    let twist := openedKaroubiBalancedOfMonodromySum (J₀) F T D neutral neutral even passage monodromy
    ∀ Q : K, ScalarSimple Q → (grades).homogeneous Q 1 → twist.twist.app Q = -𝟙 Q →
      ∃ (Y : K) (cup : 𝟙_ K ⟶ Y ⊗ Q) (cap : Y ⊗ Q ⟶ 𝟙_ K),
        cup ≫ cap = 𝟙 (𝟙_ K) ∧ twist.twist.app Q = selfExchangeCurl cup cap := by
  intro twist Q simpleQ neutralQ oddQ
  have sectors : ∀ X, D.Homogeneous X 1 → T.twist.app X = 𝟙 X →
      ∃ A : E, Nonempty ((centralImage (J₀)).obj A ≅ X) := by
    intro X grade fixed
    exact ⟨⟨X, grade, fixed⟩, ⟨Iso.refl X⟩⟩
  let invQ := (grades).simpleTensorInverseOfEvenCopies twist
    (openedKaroubi_even_unitCopies (J₀) F T D neutral neutral even sourceSquare sectors B semisimple) simpleQ
  obtain ⟨R, hR, ⟨e₁⟩⟩ := openedNeutralCorner_exists_iso D T F Q neutralQ
  obtain ⟨P, base, self, ⟨e₂⟩⟩ := projections R
  let e := e₁ ≪≫ e₂
  have sourceNeutral : D.Homogeneous (show C from P.X) 1 := by
    rw [show (show C from P.X) = (show C from R.X) from base]
    exact hR
  have neutralP : (grades).homogeneous P 1 := (grades).retract e.inv e.hom e.inv_hom_id neutralQ
  have oddP : twist.twist.app P = -𝟙 P := by
    apply (cancel_epi e.hom).1
    have slide : e.hom ≫ twist.twist.app P = twist.twist.app Q ≫ e.hom := twist.twist.naturality e.hom
    rw [slide, oddQ]
    exact ((Preadditive.neg_comp (𝟙 Q) e.hom).trans (congrArg Neg.neg (Category.id_comp e.hom))).trans
      (((Preadditive.comp_neg e.hom (𝟙 P)).trans (congrArg Neg.neg (Category.comp_id e.hom))).symm)
  have canonicalP : (openedTwist).app P.X =
      rightTensorCurl (η_ P.X (P.Xᘁ)) (dO.adjoint (η_ P.X (P.Xᘁ))) (β_ P.X P.X).hom :=
    canonical (show C from P.X) sourceNeutral
  have mate : dO.adjoint (P.pᘁ) = P.pᘁ :=
    starMate_of_rightCurl_natural dO P.p self (by
      rw [← canonicalP]
      exact (openedTwist).naturality P.p)
  have readOdd : P.p ≫ rightTensorCurl (η_ P.X (P.Xᘁ)) (dO.adjoint (η_ P.X (P.Xᘁ))) (β_ P.X P.X).hom = -P.p := by
    have read := congrArg Karoubi.Hom.f oddP
    change P.p ≫ (openedTwist).app P.X = -P.p at read
    exact (congrArg (P.p ≫ ·) canonicalP).symm.trans read
  let invP : TensorInverse P :=
    ⟨invQ.inverse,
      whiskerRightIso e.symm invQ.inverse ≪≫ invQ.tensorInverseIso,
      whiskerLeftIso invQ.inverse e.symm ≪≫ invQ.inverseTensorIso⟩
  have symmetric := twist.neutral_transparent (grades) neutralP P
  obtain ⟨U, cup, cap, normalized, oddCurl⟩ := normalized_oddCurl_of_rightMate dO
    (openedUnit_scalarSimple (J := J₀) (F := F)) (openedKaroubiUnit_scalarSimple (J₀) F)
    row P invP symmetric self mate readOdd
  have braidP := selfExchange_eq_neg_of_curl (openedKaroubiUnit_scalarSimple (J₀) F) invP cup cap normalized oddCurl
  have braidQ : (β_ Q Q).hom = -𝟙 (Q ⊗ Q) := by
    have _ : IsIso (e.hom ⊗ₘ e.hom) := (e ⊗ᵢ e).isIso_hom
    apply (cancel_mono (e.hom ⊗ₘ e.hom)).1
    rw [← BraidedCategory.braiding_naturality, braidP, Preadditive.comp_neg, Preadditive.neg_comp,
      Category.comp_id, Category.id_comp]
  let cupQ := invQ.inverseTensorIso.inv
  let capQ := invQ.inverseTensorIso.hom
  have loopQ : cupQ ≫ capQ = 𝟙 (𝟙_ K) := invQ.inverseTensorIso.inv_hom_id
  have curlQ := selfExchangeCurl_scalar_loop cupQ capQ
    (show (β_ Q Q).hom = (-1 : ℂ) • 𝟙 (Q ⊗ Q) by rw [braidQ, neg_smul, one_smul])
    (show cupQ ≫ capQ = (1 : ℂ) • 𝟙 (𝟙_ K) by rw [loopQ, one_smul])
  refine ⟨invQ.inverse, cupQ, capQ, loopQ, ?_⟩
  rw [curlQ, mul_one, neg_smul, one_smul, oddQ]

variable {P : Type uP} [Category.{vP} P] [Preadditive P]

end Canonical

end SymPlGH.CompactOpening
