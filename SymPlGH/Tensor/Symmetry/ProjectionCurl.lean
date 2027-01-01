module

public import SymPlGH.Literature.CompactOpeningRightCurlCorner
public import SymPlGH.Tensor.Symmetry.KaroubiMates
public import SymPlGH.Tensor.Symmetry.CurlNatural

/-!
# The dagger curl on the projection completion

See Theorem 13.32 and Lemma 13.33. On the projection completion of a braided
monoidal dagger category with right duals whose mates of projections are projections, the curl
of a range `(X, p)` with its cup and the adjoint cap is the compression `p θ_X` of the curl of
`X` (`projectionCurl_hom_f`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory Idempotents SymPlGH.ComplexDagger SymPlGH.Decision.Spaces
  SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  (D : MonoidalDagger C)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal IdempotentCompletion.braided
  IdempotentCompletion.rightRigid CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

/-- The projection property of the dagger category is monoidal. -/
local instance projectionCurlMonoidal : (projectionProperty D.toComplexDagger).IsMonoidal :=
  DaggerKaroubi.projection_monoidal D

variable (dual : ∀ X : Karoubi C, projectionProperty D.toComplexDagger X →
  projectionProperty D.toComplexDagger (Xᘁ))

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The curl of a range is the compressed curl of its object.** -/
theorem projectionCurl_hom_f (P : DaggerKaroubi D.toComplexDagger) :
    letI := fullRightRigid _ dual
    (rightTensorCurl (η_ P Pᘁ) ((DaggerKaroubi.monoidalDagger D).adjoint (η_ P Pᘁ))
      (β_ P P).hom).hom.f =
      P.obj.p ≫ rightTensorCurl (η_ P.obj.X (P.obj.X)ᘁ) (D.adjoint (η_ P.obj.X (P.obj.X)ᘁ))
        (β_ P.obj.X P.obj.X).hom := by
  let _ := fullRightRigid _ dual
  have selfP : D.adjoint P.obj.p = P.obj.p := P.property
  have selfD : D.adjoint ((P.obj.p)ᘁ) = (P.obj.p)ᘁ := dual P.obj P.property
  have cupSlide : η_ P.obj.X (P.obj.X)ᘁ ≫ (𝟙 P.obj.X ⊗ₘ (P.obj.p)ᘁ) =
      η_ P.obj.X (P.obj.X)ᘁ ≫ (P.obj.p ⊗ₘ 𝟙 (P.obj.X)ᘁ) := by
    rw [id_tensorHom, tensorHom_id, coevaluation_comp_rightAdjointMate]
  have capSlide : (𝟙 P.obj.X ⊗ₘ (P.obj.p)ᘁ) ≫ D.adjoint (η_ P.obj.X (P.obj.X)ᘁ) =
      (P.obj.p ⊗ₘ 𝟙 (P.obj.X)ᘁ) ≫ D.adjoint (η_ P.obj.X (P.obj.X)ᘁ) := by
    have e := congrArg D.adjoint cupSlide
    simpa only [D.adjoint_comp, DaggerKaroubi.adjoint_tensor, D.adjoint_id, selfP, selfD] using e
  have key := rightTensorCurl_corner_f P.obj (P.obj)ᘁ (η_ P.obj.X (P.obj.X)ᘁ)
    (D.adjoint (η_ P.obj.X (P.obj.X)ᘁ)) cupSlide capSlide
  have hc : (η_ P Pᘁ).hom = selfExchangeCupCorner (P.obj)ᘁ P.obj (η_ P.obj.X (P.obj.X)ᘁ) := by
    apply Karoubi.hom_ext
    change 𝟙 _ ≫ η_ P.obj.X (P.obj.X)ᘁ ≫ (P.obj.p ⊗ₘ (P.obj.p)ᘁ) =
      η_ P.obj.X (P.obj.X)ᘁ ≫ (P.obj.p ⊗ₘ (P.obj.p)ᘁ)
    rw [Category.id_comp]
  have hk : ((DaggerKaroubi.monoidalDagger D).adjoint (η_ P Pᘁ)).hom =
      selfExchangeCapCorner (P.obj)ᘁ P.obj (D.adjoint (η_ P.obj.X (P.obj.X)ᘁ)) := by
    apply Karoubi.hom_ext
    change D.adjoint (𝟙 _ ≫ η_ P.obj.X (P.obj.X)ᘁ ≫ (P.obj.p ⊗ₘ (P.obj.p)ᘁ)) =
      (P.obj.p ⊗ₘ (P.obj.p)ᘁ) ≫ D.adjoint (η_ P.obj.X (P.obj.X)ᘁ)
    rw [Category.id_comp, D.adjoint_comp, DaggerKaroubi.adjoint_tensor, selfP, selfD]
  refine Eq.trans ?_ key
  change (rightTensorCurl (η_ P Pᘁ).hom ((DaggerKaroubi.monoidalDagger D).adjoint (η_ P Pᘁ)).hom
    (β_ P.obj P.obj).hom).f = _
  rw [hc, hk]

variable (natC : ∀ {X Y : C} (g : X ⟶ Y),
  g ≫ rightTensorCurl (η_ Y Yᘁ) (D.adjoint (η_ Y Yᘁ)) (β_ Y Y).hom =
    rightTensorCurl (η_ X Xᘁ) (D.adjoint (η_ X Xᘁ)) (β_ X X).hom ≫ g)

variable (balC : ∀ X Y : C,
  rightTensorCurl (η_ (X ⊗ Y) (X ⊗ Y)ᘁ) (D.adjoint (η_ (X ⊗ Y) (X ⊗ Y)ᘁ)) (β_ (X ⊗ Y) (X ⊗ Y)).hom =
    ((β_ X Y).hom ≫ (β_ Y X).hom) ≫
      (rightTensorCurl (η_ X Xᘁ) (D.adjoint (η_ X Xᘁ)) (β_ X X).hom ⊗ₘ
        rightTensorCurl (η_ Y Yᘁ) (D.adjoint (η_ Y Yᘁ)) (β_ Y Y).hom))

include natC balC in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- **The curl of the ranges is balanced** when the curl of the base is natural and balanced. -/
theorem projectionCurl_balanced (P Q : DaggerKaroubi D.toComplexDagger) :
    letI := fullRightRigid _ dual
    rightTensorCurl (η_ (P ⊗ Q) (P ⊗ Q)ᘁ) ((DaggerKaroubi.monoidalDagger D).adjoint (η_ (P ⊗ Q) (P ⊗ Q)ᘁ))
        (β_ (P ⊗ Q) (P ⊗ Q)).hom =
      ((β_ P Q).hom ≫ (β_ Q P).hom) ≫
        (rightTensorCurl (η_ P Pᘁ) ((DaggerKaroubi.monoidalDagger D).adjoint (η_ P Pᘁ)) (β_ P P).hom ⊗ₘ
          rightTensorCurl (η_ Q Qᘁ) ((DaggerKaroubi.monoidalDagger D).adjoint (η_ Q Qᘁ))
            (β_ Q Q).hom) := by
  let _ := fullRightRigid _ dual
  apply DaggerKaroubi.underlying_injective D.toComplexDagger
  rw [DaggerKaroubi.underlying, DaggerKaroubi.underlying]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Karoubi.comp_f]
  rw [show (β_ P Q).hom.hom.f = (P.obj.p ⊗ₘ Q.obj.p) ≫ (β_ P.obj.X Q.obj.X).hom from rfl,
    show (β_ Q P).hom.hom.f = (Q.obj.p ⊗ₘ P.obj.p) ≫ (β_ Q.obj.X P.obj.X).hom from rfl,
    show ∀ {A B A' B' : DaggerKaroubi D.toComplexDagger} (f : A ⟶ A') (g : B ⟶ B'),
      (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f from fun _ _ => rfl,
    projectionCurl_hom_f, projectionCurl_hom_f, projectionCurl_hom_f]
  change (P.obj.p ⊗ₘ Q.obj.p) ≫ rightTensorCurl (η_ (P.obj.X ⊗ Q.obj.X) (P.obj.X ⊗ Q.obj.X)ᘁ)
    (D.adjoint (η_ (P.obj.X ⊗ Q.obj.X) (P.obj.X ⊗ Q.obj.X)ᘁ))
    (β_ (P.obj.X ⊗ Q.obj.X) (P.obj.X ⊗ Q.obj.X)).hom = _
  set θX := rightTensorCurl (η_ P.obj.X P.obj.Xᘁ) (D.adjoint (η_ P.obj.X P.obj.Xᘁ))
    (β_ P.obj.X P.obj.X).hom
  set θY := rightTensorCurl (η_ Q.obj.X Q.obj.Xᘁ) (D.adjoint (η_ Q.obj.X Q.obj.Xᘁ))
    (β_ Q.obj.X Q.obj.X).hom
  have comm : (P.obj.p ⊗ₘ Q.obj.p) ≫ (θX ⊗ₘ θY) = (θX ⊗ₘ θY) ≫ (P.obj.p ⊗ₘ Q.obj.p) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, natC, natC]
  have pq : (P.obj.p ⊗ₘ Q.obj.p) ≫ (P.obj.p ⊗ₘ Q.obj.p) = P.obj.p ⊗ₘ Q.obj.p := by
    rw [tensorHom_comp_tensorHom, P.obj.idem, Q.obj.idem]
  have qp : (Q.obj.p ⊗ₘ P.obj.p) ≫ (Q.obj.p ⊗ₘ P.obj.p) = Q.obj.p ⊗ₘ P.obj.p := by
    rw [tensorHom_comp_tensorHom, P.obj.idem, Q.obj.idem]
  rw [balC]
  calc
    _ = (β_ P.obj.X Q.obj.X).hom ≫ (β_ Q.obj.X P.obj.X).hom ≫ (θX ⊗ₘ θY) ≫
        (P.obj.p ⊗ₘ Q.obj.p) := by
      simp only [Category.assoc]
      rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc, comm]
    _ = _ := by
      simp only [Category.assoc]
      rw [BraidedCategory.braiding_naturality_assoc, reassoc_of% qp,
        BraidedCategory.braiding_naturality_assoc, ← tensorHom_comp_tensorHom, reassoc_of% pq, comm]

end SymPlGH.Tensor.Symmetry
