module

public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers
public import SymPlGH.Tensor.Symmetry.CurlAdjoint

/-!
# The exchanged conjugate pair of an even object

See Theorem 13.32. The curl through the inverse crossing is the snake of the cup with
the crossed cap (`rightTensorCurl_inv`). With a unitary braiding the adjoint of the curl is that
curl, so a trivial curl makes the crossed adjoint cup an evaluation for the cup, and by uniqueness
of evaluations it is the evaluation (`evaluation_of_curl_trivial`). On an even object the twist
is trivial and, on grade one, it is the curl; so the cup and the adjoint of the evaluation form a
conjugate pair of the even part whose cups are exchanged by the symmetry
(`exists_exchanged_of_curl`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory SymPlGH.CompactOpening

universe u v

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- **The curl through the inverse crossing is the snake through the crossed cap.** -/
theorem rightTensorCurl_inv {X D : C} (c : 𝟙_ C ⟶ X ⊗ D) (k : X ⊗ D ⟶ 𝟙_ C) :
    rightTensorCurl c k (β_ X X).inv =
      (λ_ X).inv ≫ c ▷ X ≫ (α_ X D X).hom ≫ X ◁ ((β_ D X).hom ≫ k) ≫ (ρ_ X).hom := by
  have hex : X ◁ (β_ D X).hom = (α_ X D X).inv ≫ (β_ (X ⊗ D) X).hom ≫ (α_ X X D).inv ≫
      (β_ X X).inv ▷ D ≫ (α_ X X D).hom := by
    rw [reassoc_of% (BraidedCategory.hexagon_reverse X D X)]
    simp
  rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% hex]
  simp only [rightTensorCurl, Category.assoc, Iso.hom_inv_id_assoc,
    BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]

variable [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

/-- **A trivial curl makes the evaluation the crossed adjoint cup.** -/
theorem evaluation_of_curl_trivial
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    {X Y : C} [ExactPairing X Y]
    (trivial : rightTensorCurl (η_ X Y) (d.adjoint (η_ X Y)) (β_ X X).hom = 𝟙 X) :
    ε_ X Y = (β_ Y X).hom ≫ d.adjoint (η_ X Y) := by
  have inv : rightTensorCurl (η_ X Y) (d.adjoint (η_ X Y)) (β_ X X).inv = 𝟙 X := by
    rw [← unitaryBraiding, ← adjoint_rightTensorCurl, trivial, d.adjoint_id]
  rw [rightTensorCurl_inv] at inv
  have snake : (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫
      X ◁ ((β_ Y X).hom ≫ d.adjoint (η_ X Y)) = (ρ_ X).inv :=
    (Iso.comp_hom_eq_id (ρ_ X)).mp (by simpa only [Category.assoc] using inv)
  apply (tensorLeftHomEquiv X X Y (𝟙_ C)).injective
  change (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y =
    (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ((β_ Y X).hom ≫ d.adjoint (η_ X Y))
  rw [ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc, snake]

end Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [LeftRigidCategory C]
  [IsIdempotentComplete C] [RightRigidCategory C]
  {Γ : Type*} [CommGroup Γ] [Fintype Γ] (D : GradeProjectors C Γ)
  (T : D.toStructuralGrading.Balanced) (d : MonoidalDagger C)

/-- **The cups of an even object are exchanged by the symmetry** (Theorem 13.32): when the twist
is the curl on grade one and the braiding is unitary, the cup of an even object with an even
right dual and the adjoint of its evaluation form a conjugate pair of the even part, and the
symmetry carries the second cup to the first. -/
theorem exists_exchanged_of_curl
    (unitaryBraiding : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
    (canonical : ∀ X : C, D.Homogeneous X 1 → T.twist.app X =
      rightTensorCurl (η_ X (Xᘁ)) (d.adjoint (η_ X (Xᘁ))) (β_ X X).hom)
    (V0 : D.Even T) (dual : D.evenProperty T (V0.obj)ᘁ) :
    ∃ P : ConjugatePair (D.evenDagger T d) V0, P.r ≫ (β_ P.dual V0).hom = P.s := by
  have trivial : rightTensorCurl (η_ V0.obj (V0.obj)ᘁ) (d.adjoint (η_ V0.obj (V0.obj)ᘁ))
      (β_ V0.obj V0.obj).hom = 𝟙 _ :=
    (canonical V0.obj V0.property.1).symm.trans V0.property.2
  have ev := evaluation_of_curl_trivial d unitaryBraiding trivial
  let W : D.Even T := ⟨(V0.obj)ᘁ, dual⟩
  refine ⟨{ dual := W
            s := ObjectProperty.homMk (η_ V0.obj (V0.obj)ᘁ)
            r := ObjectProperty.homMk (d.adjoint (ε_ V0.obj (V0.obj)ᘁ))
            zig := ?_
            zag := ?_ }, ?_⟩
  · apply ObjectProperty.hom_ext
    change (V0.obj)ᘁ ◁ η_ V0.obj (V0.obj)ᘁ ≫ (α_ _ _ _).inv ≫
        d.adjoint (d.adjoint (ε_ V0.obj (V0.obj)ᘁ)) ▷ (V0.obj)ᘁ = (ρ_ _).hom ≫ (λ_ _).inv
    rw [d.adjoint_adjoint]
    exact ExactPairing.coevaluation_evaluation V0.obj (V0.obj)ᘁ
  · apply ObjectProperty.hom_ext
    change η_ V0.obj (V0.obj)ᘁ ▷ V0.obj ≫ (α_ _ _ _).hom ≫
        V0.obj ◁ d.adjoint (d.adjoint (ε_ V0.obj (V0.obj)ᘁ)) = (λ_ _).hom ≫ (ρ_ _).inv
    rw [d.adjoint_adjoint]
    exact ExactPairing.evaluation_coevaluation V0.obj (V0.obj)ᘁ
  · apply ObjectProperty.hom_ext
    change d.adjoint (ε_ V0.obj (V0.obj)ᘁ) ≫ (β_ (V0.obj)ᘁ V0.obj).hom = η_ V0.obj (V0.obj)ᘁ
    rw [ev, d.adjoint_comp, d.adjoint_adjoint, unitaryBraiding, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

end SymPlGH.Tensor.Symmetry
