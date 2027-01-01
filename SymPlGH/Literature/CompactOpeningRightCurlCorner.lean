module

public import SymPlGH.Literature.CompactOpeningCurlNormalization
public import SymPlGH.Literature.RightTensorCurl

/-! # The physical right curl in an idempotent corner -/

@[expose] public section

noncomputable section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory Idempotents MonoidalOpposite
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)

universe u v w z

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The ordinary right self-exchange curl is carried by a strong braided functor. -/
theorem map_rightSelfExchangeCurl {P : Type w} [Category.{z} P] [MonoidalCategory P] [BraidedCategory P]
    (F : C ⥤ P) [F.Braided] {X D : C} (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C) :
    F.map (rightTensorCurl cup cap (β_ X X).hom) =
      rightTensorCurl (ε F ≫ F.map cup ≫ δ F X D) (μ F X D ≫ F.map cap ≫ η F)
        (β_ (F.obj X) (F.obj X)).hom := by
  rw [map_rightTensorCurl, Functor.LaxBraided.braided_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- The physical right self-exchange curl and the palette's left curl agree with the
cup and cap carried across the braiding. -/
theorem rightTensorCurl_eq_selfExchangeCurl {X D : C} (cup : 𝟙_ C ⟶ X ⊗ D) (cap : X ⊗ D ⟶ 𝟙_ C) :
    rightTensorCurl cup cap (β_ X X).hom =
      selfExchangeCurl (cup ≫ (β_ D X).inv) ((β_ D X).hom ≫ cap) := by
  have read := congrArg (fun f : mop X ⟶ mop X => f.unmop) (map_rightSelfExchangeCurl (mopFunctor C) cup cap)
  change rightTensorCurl cup cap (β_ X X).hom = selfExchangeCurl
    (𝟙 (𝟙_ C) ≫ cup ≫ (β_ D X).inv) ((β_ D X).hom ≫ cap ≫ 𝟙 (𝟙_ C)) at read
  simpa only [Category.id_comp, Category.comp_id] using read

/-- The monoidal structure on `Karoubi C`. -/
local instance karoubiPhysicalCurlMonoidal : MonoidalCategory (Karoubi C) := IdempotentCompletion.monoidal
/-- The braiding on `Karoubi C`. -/
local instance karoubiPhysicalCurlBraided : BraidedCategory (Karoubi C) := IdempotentCompletion.braided

private def mopCorner (X : Karoubi C) : Karoubi Cᴹᵒᵖ :=
  ⟨mop X.X, X.p.mop, congrArg (fun f : X.X ⟶ X.X => f.mop) X.idem⟩

/-- The right-oriented physical curl obeys the same mate-idempotent compression rule. -/
theorem rightTensorCurl_corner_f (X D : Karoubi C)
    (cup : 𝟙_ C ⟶ X.X ⊗ D.X) (cap : X.X ⊗ D.X ⟶ 𝟙_ C)
    (cupSlide : cup ≫ (𝟙 X.X ⊗ₘ D.p) = cup ≫ (X.p ⊗ₘ 𝟙 D.X))
    (capSlide : (𝟙 X.X ⊗ₘ D.p) ≫ cap = (X.p ⊗ₘ 𝟙 D.X) ≫ cap) :
    (rightTensorCurl (selfExchangeCupCorner D X cup) (selfExchangeCapCorner D X cap) (β_ X X).hom).f =
      X.p ≫ rightTensorCurl cup cap (β_ X.X X.X).hom := by
  let X' := mopCorner X
  let D' := mopCorner D
  have cu := congrArg (fun f : 𝟙_ C ⟶ X.X ⊗ D.X => f.mop) cupSlide
  have ca := congrArg (fun f : X.X ⊗ D.X ⟶ 𝟙_ C => f.mop) capSlide
  have read := selfExchangeCurl_corner_f X' D' cup.mop cap.mop cu ca
  exact congrArg (fun f : mop X.X ⟶ mop X.X => f.unmop) read

section Normalized

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- `Karoubi C` is a `ℂ`-linear category. -/
local instance karoubiPhysicalCurlLinear : Linear ℂ (Karoubi C) := karoubiLinear ℂ
/-- The tensor product on `Karoubi C` is additive in each variable. -/
local instance karoubiPhysicalCurlPreadditive : MonoidalPreadditive (Karoubi C) := karoubi_monoidal_preadditive
/-- The tensor product on `Karoubi C` is `ℂ`-linear in each variable. -/
local instance karoubiPhysicalCurlMonoidalLinear : MonoidalLinear ℂ (Karoubi C) := karoubi_monoidal_linear

/-- An odd physical curl on a self-adjoint cut supplies the normalized left pair required
by the neutral comparison. The cap slide follows by taking the adjoint of the cup slide. -/
theorem normalized_oddCurl_of_rightCorner (d : MonoidalDagger C)
    (unit : ScalarSimple (𝟙_ C)) (unitK : ScalarSimple (𝟙_ (Karoubi C)))
    (row : d.toComplexDagger.RowState (𝟙_ C)) (X D : Karoubi C)
    (inverse : TensorInverse X) (symmetric : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 (X ⊗ X))
    (selfX : d.adjoint X.p = X.p) (selfD : d.adjoint D.p = D.p)
    (cup : 𝟙_ C ⟶ X.X ⊗ D.X) (cupSlide : cup ≫ (𝟙 X.X ⊗ₘ D.p) = cup ≫ (X.p ⊗ₘ 𝟙 D.X))
    (odd : X.p ≫ rightTensorCurl cup (d.adjoint cup) (β_ X.X X.X).hom = -X.p) :
    ∃ (u : 𝟙_ (Karoubi C) ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ (Karoubi C)),
      u ≫ v = 𝟙 (𝟙_ (Karoubi C)) ∧ selfExchangeCurl u v = -𝟙 X := by
  let c := selfExchangeCupCorner D X cup
  let b := selfExchangeCapCorner D X (d.adjoint cup)
  have capSlide : (𝟙 X.X ⊗ₘ D.p) ≫ d.adjoint cup = (X.p ⊗ₘ 𝟙 D.X) ≫ d.adjoint cup := by
    have eq := congrArg (fun f : 𝟙_ C ⟶ X.X ⊗ D.X => d.adjoint f) cupSlide
    simpa only [d.adjoint_comp, ComplexDagger.DaggerKaroubi.adjoint_tensor, d.adjoint_id, selfX, selfD] using eq
  have oddRight : rightTensorCurl c b (β_ X X).hom = -𝟙 X := by
    apply Karoubi.hom_ext
    change (rightTensorCurl c b (β_ X X).hom).f = -X.p
    exact (rightTensorCurl_corner_f X D cup _ cupSlide capSlide).trans odd
  let u := c ≫ (β_ D X).inv
  let v := (β_ D X).hom ≫ b
  have oddLeft : selfExchangeCurl u v = -𝟙 X := (rightTensorCurl_eq_selfExchangeCurl c b).symm.trans oddRight
  obtain ⟨r, hr, loop⟩ := selfExchangeCorner_loop_nonnegative d unit row D X selfD selfX cup
  have readLoop : u ≫ v = (r : ℂ) • 𝟙 (𝟙_ (Karoubi C)) := by
    simpa only [u, v, Category.assoc, Iso.inv_hom_id_assoc] using loop
  exact ⟨u, v, (selfExchange_normalized_of_odd_curl unitK inverse symmetric u v ⟨r, hr, readLoop⟩ oddLeft).1,
    oddLeft⟩

variable [RightRigidCategory C]

/-- `Karoubi C` is right rigid: every object has a right dual. -/
local instance karoubiPhysicalCurlRightRigid : RightRigidCategory (Karoubi C) := IdempotentCompletion.rightRigid

/-- With a star-compatible right mate, use the actual right coevaluation of the
underlying object to normalize the odd Karoubi curl. -/
theorem normalized_oddCurl_of_rightMate (d : MonoidalDagger C)
    (unit : ScalarSimple (𝟙_ C)) (unitK : ScalarSimple (𝟙_ (Karoubi C)))
    (row : d.toComplexDagger.RowState (𝟙_ C)) (X : Karoubi C)
    (inverse : TensorInverse X) (symmetric : (β_ X X).hom ≫ (β_ X X).hom = 𝟙 (X ⊗ X))
    (self : d.adjoint X.p = X.p) (starMate : d.adjoint (X.pᘁ) = X.pᘁ)
    (odd : X.p ≫ rightTensorCurl (η_ X.X (X.Xᘁ)) (d.adjoint (η_ X.X (X.Xᘁ)))
      (β_ X.X X.X).hom = -X.p) :
    ∃ (D : Karoubi C) (u : 𝟙_ (Karoubi C) ⟶ D ⊗ X) (v : D ⊗ X ⟶ 𝟙_ (Karoubi C)),
      u ≫ v = 𝟙 (𝟙_ (Karoubi C)) ∧ selfExchangeCurl u v = -𝟙 X := by
  refine ⟨Xᘁ, normalized_oddCurl_of_rightCorner d unit unitK row X (Xᘁ) inverse symmetric self
    starMate (η_ X.X (X.Xᘁ)) ?_ odd⟩
  change η_ X.X (X.Xᘁ) ≫ (𝟙 X.X ⊗ₘ (X.pᘁ)) = η_ X.X (X.Xᘁ) ≫ (X.p ⊗ₘ 𝟙 (X.Xᘁ))
  simpa only [id_tensorHom, tensorHom_id] using coevaluation_comp_rightAdjointMate X.p

end Normalized

end SymPlGH.CompactOpening
