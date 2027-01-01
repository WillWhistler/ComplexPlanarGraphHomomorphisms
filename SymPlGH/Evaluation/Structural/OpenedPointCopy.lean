module

public import SymPlGH.Evaluation.Structural.OpenedFiniteType
public import SymPlGH.Tensor.Symmetry.Changed
public import SymPlGH.Evaluation.Symmetric.CodeComul

/-!
# The coproduct of the code copies each opened point

See Section 17. If the coproduct
`μ†` of the code category copies each point of the fibre (`ComulPoint`), then on the first opening
the opened point carried to the code range is copied by the coproduct of the code range
(`openedCodePoint_copy`), hence on every unit component (`pointCopy_of`). The coend coefficient of
the tensor of two opened points carries the passage of the second code leg over the first; it is
removed by balancing with the symmetry of the code category, since the fibre vector `p_a ⊗ p_a` is
symmetric.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames
open scoped TensorProduct

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

/-- **The coproduct of the code copies each point** of the fibre: `μ†(p_a) = p_a ⊗ p_a`. -/
def ComulPoint : Prop :=
  ∀ a, (K.fib.map (K.daggerS.adjoint K.mul)).hom (K.point a) =
    (μ K.fib K.code K.code).hom (K.point a ⊗ₜ[ℂ] K.point a)

/-- The code iso intertwines the coproducts. -/
theorem codeIso_comul :
    K.codeIso.hom ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin) =
      (centralImage K.J).map (K.daggerS.adjoint K.mul) ≫ δ (centralImage K.J) K.code K.code ≫
        (K.codeIso.hom ⊗ₘ K.codeIso.hom) := by
  have hμ : Φ.rangeDagger.adjoint (μ (centralImage K.J) K.code K.code) =
      δ (centralImage K.J) K.code K.code := by
    rw [← K.daggerFibre.tensorUnitary, Φ.rangeDagger.adjoint_adjoint]
  have h := congrArg Φ.rangeDagger.adjoint K.mul_real
  simp only [Φ.rangeDagger.adjoint_comp, SymPlGH.Tensor.Symmetry.adjoint_tensorHom, K.codeIso_unitary,
    K.daggerFibre.preserves, hμ] at h
  have e : (K.codeIso.inv ⊗ₘ K.codeIso.inv) ≫ (K.codeIso.hom ⊗ₘ K.codeIso.hom) = 𝟙 _ := by
    simp only [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]
  calc K.codeIso.hom ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin)
      = K.codeIso.hom ≫ (Φ.rangeDagger.adjoint (mulRange Φ Kin) ≫
          (K.codeIso.inv ⊗ₘ K.codeIso.inv)) ≫ (K.codeIso.hom ⊗ₘ K.codeIso.hom) := by
        rw [Category.assoc, e, Category.comp_id]
    _ = _ := by
        rw [← h]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The central image is braided for the braiding of the ranges. -/
theorem centralImage_braiding (A B : K.S) :
    (centralImage K.J).map (β_ A B).hom ≫ δ (centralImage K.J) B A =
      δ (centralImage K.J) A B ≫ (β_ ((centralImage K.J).obj A) ((centralImage K.J).obj B)).hom := by
  have h := Functor.LaxBraided.braided (F := K.J) A B
  have h2 := congrArg (fun f => (Center.forget Φ.Ranges).map f) h
  simp only [Functor.map_comp] at h2
  have hβ : (Center.forget Φ.Ranges).map (β_ (K.J.obj A) (K.J.obj B)).hom =
      (β_ ((centralImage K.J).obj A) ((centralImage K.J).obj B)).hom :=
    K.passage_forward A ((centralImage K.J).obj B)
  have hm : ∀ X Y : K.S, μ (centralImage K.J) X Y = (Center.forget Φ.Ranges).map (μ K.J X Y) := by
    intro X Y
    simp only [centralImage, Functor.LaxMonoidal.comp_μ, Center.forget_μ]
    exact Category.id_comp _
  rw [hβ, ← hm, ← hm] at h2
  have e1 := Functor.Monoidal.δ_μ (centralImage K.J) A B
  have e2 := Functor.Monoidal.μ_δ (centralImage K.J) B A
  calc (centralImage K.J).map (β_ A B).hom ≫ δ (centralImage K.J) B A
      = (δ (centralImage K.J) A B ≫ μ (centralImage K.J) A B) ≫
          (centralImage K.J).map (β_ A B).hom ≫ δ (centralImage K.J) B A := by
        rw [e1, Category.id_comp]
    _ = δ (centralImage K.J) A B ≫ (μ (centralImage K.J) A B ≫
          (centralImage K.J).map (β_ A B).hom) ≫ δ (centralImage K.J) B A := by
        simp only [Category.assoc]
    _ = δ (centralImage K.J) A B ≫ ((β_ ((centralImage K.J).obj A) ((centralImage K.J).obj B)).hom ≫
          μ (centralImage K.J) B A) ≫ δ (centralImage K.J) B A :=
        congrArg (fun t => δ (centralImage K.J) A B ≫ t ≫ δ (centralImage K.J) B A) h2
    _ = δ (centralImage K.J) A B ≫ (β_ ((centralImage K.J).obj A) ((centralImage K.J).obj B)).hom ≫
          (μ (centralImage K.J) B A ≫ δ (centralImage K.J) B A) := by
        simp only [Category.assoc]
    _ = _ := by rw [e2, Category.comp_id]

/-- The fibre vector `p_a ⊗ p_a` is fixed by the symmetry of the code category. -/
theorem fib_braiding_point (a : K.Point) :
    (K.fib.map (β_ K.code K.code).hom).hom ((μ K.fib K.code K.code).hom (K.point a ⊗ₜ[ℂ] K.point a)) =
      (μ K.fib K.code K.code).hom (K.point a ⊗ₜ[ℂ] K.point a) := by
  have h := congrArg (fun f => f.hom (K.point a ⊗ₜ[ℂ] K.point a))
    (Functor.LaxBraided.braided (F := K.fib) K.code K.code)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.MonoidalCategory.braiding_hom_apply] at h
  exact h

/-- The coefficient of the tensor of two opened points, after balancing by the symmetry. -/
theorem copy_coefficient :
    ((centralImage K.J).map (β_ K.code K.code).hom ▷ 𝟙_ Φ.Ranges) ≫
        (ρ_ _).hom ≫ δ (centralImage K.J) K.code K.code ≫ (K.codeIso.hom ⊗ₘ K.codeIso.hom) =
      (centralImage K.J).obj (K.code ⊗ K.code) ◁ (λ_ (𝟙_ Φ.Ranges)).inv ≫
        compositionCoefficient (I := centralImage K.J)
          (rightCoefficient (I := centralImage K.J) (𝟙_ Φ.Ranges) ((ρ_ _).hom ≫ K.codeIso.hom))
          (leftCoefficient K.J (codeRange Φ Kin) ((ρ_ _).hom ≫ K.codeIso.hom)) := by
  unfold compositionCoefficient rightCoefficient leftCoefficient leftRoute
  rw [K.passage_forward]
  have hb := K.centralImage_braiding K.code K.code
  rw [rightUnitor_naturality_assoc]
  erw [reassoc_of% hb]
  rw [MonoidalCategory.tensorHom_def]
  erw [← BraidedCategory.braiding_naturality_right_assoc]
  monoidal

/-- **The coproduct of the code copies the opened point** on the first opening. -/
theorem openedCodePoint_copy (h : K.ComulPoint) (a : K.Point) :
    (CompactOpening.comp (of (I := centralImage K.J) (F := K.fib) K.code
        ((ρ_ _).hom ≫ K.codeIso.hom) (K.point a))
      (source (Φ.rangeDagger.adjoint (mulRange Φ Kin))) :
        CompactOpening.Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (codeRange Φ Kin ⊗ codeRange Φ Kin)) =
      CompactOpening.comp (source (λ_ (𝟙_ Φ.Ranges)).inv)
        (tensorArrow K.J (of (I := centralImage K.J) (F := K.fib) K.code
          ((ρ_ _).hom ≫ K.codeIso.hom) (K.point a))
          (of (I := centralImage K.J) (F := K.fib) K.code ((ρ_ _).hom ≫ K.codeIso.hom) (K.point a))) := by
  rw [comp_of_source, tensorArrow_of, compPure, comp_source_of]
  have hL : ((ρ_ _).hom ≫ K.codeIso.hom) ≫ Φ.rangeDagger.adjoint (mulRange Φ Kin) =
      ((centralImage K.J).map (K.daggerS.adjoint K.mul) ▷ 𝟙_ Φ.Ranges) ≫
        ((ρ_ _).hom ≫ δ (centralImage K.J) K.code K.code ≫ (K.codeIso.hom ⊗ₘ K.codeIso.hom)) := by
    rw [Category.assoc, codeIso_comul, ← rightUnitor_naturality_assoc]
  have hv := h a
  rw [hL, of_balance]
  erw [hv]
  conv_lhs => rw [← K.fib_braiding_point a]
  rw [← of_balance, copy_coefficient]

/-- The monoidal structure on `K.Opened₁`. -/
local instance pcInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance pcInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance pcInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance pcInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

set_option maxHeartbeats 2000000 in
/-- **The coproduct of the code copies each opened point on a unit component** (for Lemma 17.15). -/
theorem pointCopy_of (h : K.ComulPoint) : K.PointCopy χ := by
  intro a
  have e := K.openedCodePoint_copy h a
  have hP : ((K.openedPoint a : 𝟙_ K.Opened₁ ⟶ (show K.Opened₁ from (centralImage K.J).obj K.code)) ≫
      (inclusion (centralImage K.J) K.fib).map K.codeIso.hom) =
      (of (I := centralImage K.J) (F := K.fib) K.code ((ρ_ _).hom ≫ K.codeIso.hom) (K.point a) :
        CompactOpening.Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (codeRange Φ Kin)) :=
    comp_of_source _ _ _
  unfold codePointC inC
  erw [hP, ← Functor.map_comp, CategoryTheory.Quotient.quotient_map_tensorHom]
  have hl : (λ_ (𝟙_ (K.Component χ))).inv = (toComponent χ).map (λ_ (𝟙_ K.Opened₁)).inv := rfl
  rw [hl]
  exact (congrArg (fun t => (toComponent χ).map t) e).trans ((toComponent χ).map_comp _ _)

/-- **Every opened point is copied by the coproduct of the code** on a unit component. -/
theorem pointCopy : K.PointCopy χ := K.pointCopy_of χ K.fib_comul_point

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
