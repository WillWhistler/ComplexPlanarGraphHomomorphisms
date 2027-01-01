module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportChart

/-!
# Separability of an algebra with a product chart from two supports

Lemma 15.17 (`H_Y` is graded-simple in every verifying component under `p`; in its proof, at `e`
the algebra in the fibre is a full matrix algebra by the two block charts of Lemma 15.17 and the graded product
chart of Lemma 15.21), Lemma 15.21 (the separability tensor).

Separability of an algebra object is the equation `sepMor d μ η = c · η^* η` (graded simplicity in every fibre,
`gradedSimple_iff_sepMor`). It passes to graded tensor products and along product charts:

* `sepMor_gradedMul`: the separability morphism of the graded tensor product `T_i ⊗ T_j` (product
  `tensorμ ≫ (μ_i ⊗ μ_j)`, unit `η_i ⊗ η_j`) is the tensor product of those of the factors. The cup of the product
  is the shuffled tensor product of the cups, and the symmetry of `T_i ⊗ T_j` with itself is the shuffled tensor
  product of the symmetries of the factors (`SymPlGH.Tensor.Symmetry.braiding_tensorμ`), so the computation splits by
  the associativity of `tensorμ` (`tensor_associativity`);
* `SupportChart.sepMor_eq`: an isomorphism of algebras unitary up to the scale `κ` carries the equation, the scalar
  divided by `κ²`.

So the separability of the two supports gives that of the algebra of the piece (`LetterSupports.separable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The structural part of the separability morphism of a graded tensor product. -/
theorem sep_shuffle (X Y : C) :
    (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫ ((X ⊗ Y) ◁ (β_ (X ⊗ Y) (X ⊗ Y)).hom) ≫ ((X ⊗ Y) ◁ tensorμ X Y X Y) ≫
        tensorμ X Y (X ⊗ X) (Y ⊗ Y) =
      (tensorμ X Y X Y ▷ (X ⊗ Y)) ≫ tensorμ (X ⊗ X) (Y ⊗ Y) X Y ≫ ((α_ X X X).hom ⊗ₘ (α_ Y Y Y).hom) ≫
        ((X ◁ (β_ X X).hom) ⊗ₘ (Y ◁ (β_ Y Y).hom)) := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymPlGH.Tensor.Symmetry.braiding_tensorμ, MonoidalCategory.whiskerLeft_comp_assoc,
    tensorμ_natural_right, tensor_associativity_assoc]

section Graded

variable (d : MonoidalDagger C) (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  {X Y : C} (mX : X ⊗ X ⟶ X) (uX : 𝟙_ C ⟶ X) (mY : Y ⊗ Y ⟶ Y) (uY : 𝟙_ C ⟶ Y)

omit [SymmetricCategory C] in
/-- The tensor product of scalar multiples is the product scalar times the tensor product. -/
theorem smul_tensorHom_smul {A B A' B' : C} (a b : ℂ) (f : A ⟶ B) (g : A' ⟶ B') :
    ((a • f) ⊗ₘ (b • g)) = (a * b) • (f ⊗ₘ g) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm, ← MonoidalCategory.tensorHom_def]

include hβ in
/-- **The separability morphism of a graded tensor product is the tensor product of those of the factors.** -/
theorem sepMor_gradedMul :
    sepMor d (gradedMul mX mY) ((λ_ (𝟙_ C)).inv ≫ (uX ⊗ₘ uY)) = (sepMor d mX uX ⊗ₘ sepMor d mY uY) := by
  have hcup : algCup d (gradedMul mX mY) ((λ_ (𝟙_ C)).inv ≫ (uX ⊗ₘ uY)) ≫ tensorμ X Y X Y =
      (λ_ (𝟙_ C)).inv ≫ (algCup d mX uX ⊗ₘ algCup d mY uY) := by
    simp only [algCup, gradedMul, d.adjoint_comp, SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom,
      adjoint_tensorμ d hβ, Category.assoc, tensorδ_tensorμ, Category.comp_id,
      MonoidalCategory.tensorHom_comp_tensorHom]
  have hΨ : (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫ ((X ⊗ Y) ◁ ((β_ (X ⊗ Y) (X ⊗ Y)).hom ≫ gradedMul mX mY)) ≫
      gradedMul mX mY =
      (tensorμ X Y X Y ▷ (X ⊗ Y)) ≫ tensorμ (X ⊗ X) (Y ⊗ Y) X Y ≫
        (((α_ X X X).hom ≫ (X ◁ ((β_ X X).hom ≫ mX)) ≫ mX) ⊗ₘ
          ((α_ Y Y Y).hom ≫ (Y ◁ ((β_ Y Y).hom ≫ mY)) ≫ mY)) := by
    have e1 : ((X ⊗ Y) ◁ (mX ⊗ₘ mY)) ≫ tensorμ X Y X Y =
        tensorμ X Y (X ⊗ X) (Y ⊗ Y) ≫ ((X ◁ mX) ⊗ₘ (Y ◁ mY)) := tensorμ_natural_right X Y mX mY
    simp only [gradedMul, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% e1, reassoc_of% (sep_shuffle X Y)]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  have hlu : (λ_ (X ⊗ Y)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ (X ⊗ Y)) ≫ tensorμ (𝟙_ C) (𝟙_ C) X Y =
      ((λ_ X).inv ⊗ₘ (λ_ Y).inv) := by
    have h2 : ((λ_ (𝟙_ C)).inv ▷ (X ⊗ Y)) ≫ tensorμ (𝟙_ C) (𝟙_ C) X Y =
        (λ_ (X ⊗ Y)).hom ≫ ((λ_ X).inv ⊗ₘ (λ_ Y).inv) := by
      rw [tensor_left_unitality X Y]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id, Category.comp_id]
    rw [h2, Iso.inv_hom_id_assoc]
  have hnat : ((algCup d mX uX ⊗ₘ algCup d mY uY) ▷ (X ⊗ Y)) ≫ tensorμ (X ⊗ X) (Y ⊗ Y) X Y =
      tensorμ (𝟙_ C) (𝟙_ C) X Y ≫ ((algCup d mX uX ▷ X) ⊗ₘ (algCup d mY uY ▷ Y)) :=
    tensorμ_natural_left _ _ X Y
  unfold sepMor
  rw [hΨ, ← MonoidalCategory.comp_whiskerRight_assoc, hcup, MonoidalCategory.comp_whiskerRight_assoc,
    reassoc_of% hnat, reassoc_of% hlu]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom]

end Graded

section Transport

variable (d : MonoidalDagger C) {A H : C} {mA : A ⊗ A ⟶ A} {uA : 𝟙_ C ⟶ A} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H}
  (φ : A ⟶ H) (κ : ℂ)

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The structural part of the separability morphism is natural for an algebra map. -/
theorem sepTail_natural (hmul : (φ ⊗ₘ φ) ≫ μ = mA ≫ φ) :
    ((φ ⊗ₘ φ) ⊗ₘ φ) ≫ (α_ H H H).hom ≫ (H ◁ ((β_ H H).hom ≫ μ)) ≫ μ =
      (α_ A A A).hom ≫ (A ◁ ((β_ A A).hom ≫ mA)) ≫ mA ≫ φ := by
  have e1 : (φ ⊗ₘ (φ ⊗ₘ φ)) ≫ (H ◁ ((β_ H H).hom ≫ μ)) = (A ◁ ((β_ A A).hom ≫ mA)) ≫ (φ ⊗ₘ φ) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      BraidedCategory.braiding_naturality_assoc, hmul]
    simp only [Category.assoc]
  rw [associator_naturality_assoc, reassoc_of% e1, hmul]

/-- **Naturality of the separability morphism** for an algebra map `φ` whose cups agree up to `κ`. -/
theorem sepMor_natural (hmul : (φ ⊗ₘ φ) ≫ μ = mA ≫ φ)
    (hcup : κ • algCup d μ η = algCup d mA uA ≫ (φ ⊗ₘ φ)) :
    κ • (φ ≫ sepMor d μ η) = sepMor d mA uA ≫ φ := by
  have key : κ • (algCup d μ η ▷ A) = (algCup d mA uA ▷ A) ≫ ((φ ⊗ₘ φ) ▷ A) := by
    rw [← MonoidalLinear.smul_whiskerRight, hcup, MonoidalCategory.comp_whiskerRight]
  unfold sepMor
  rw [← Category.assoc φ, leftUnitor_inv_naturality, Category.assoc, ← Category.assoc (𝟙_ C ◁ φ),
    whisker_exchange]
  simp only [Category.assoc]
  rw [← Linear.comp_smul, ← Linear.smul_comp, key]
  simp only [Category.assoc]
  rw [← Category.assoc (((φ ⊗ₘ φ)) ▷ A), ← MonoidalCategory.tensorHom_def, sepTail_natural φ hmul]

end Transport

namespace SupportChart

variable {d : MonoidalDagger C} {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} (S : SupportChart d μ η)
  (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
include hβ

/-- **The separability equation of the graded tensor product of the supports.** -/
theorem sepMor_graded :
    ∃ c : ℂ, sepMor d (gradedMul S.si.mul S.sj.mul) ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) =
      c • (d.adjoint ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫ ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit))) := by
  obtain ⟨ci, hi⟩ := S.si.sep
  obtain ⟨cj, hj⟩ := S.sj.sep
  refine ⟨ci * cj, ?_⟩
  rw [sepMor_gradedMul d hβ, hi, hj, smul_tensorHom_smul, d.adjoint_comp,
    SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_leftUnitor_inv,
    Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom]

omit hβ in
/-- `κ² μ^* = φ^* μ_A^* (φ ⊗ φ)`. -/
theorem adjoint_mul_eq :
    ((S.scale : ℂ) * S.scale) • d.adjoint μ =
      d.adjoint (productChart η S.lam S.rho) ≫ d.adjoint (gradedMul S.si.mul S.sj.mul) ≫
        (productChart η S.lam S.rho ⊗ₘ productChart η S.lam S.rho) := by
  set φ := productChart η S.lam S.rho
  have h1 : (d.adjoint φ ⊗ₘ d.adjoint φ) ≫ (φ ⊗ₘ φ) = ((S.scale : ℂ) * S.scale) • 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, S.chart_cogram, smul_id_tensorHom_smul_id]
  have h2 : ((S.scale : ℂ) * S.scale) • μ = (d.adjoint φ ⊗ₘ d.adjoint φ) ≫ gradedMul S.si.mul S.sj.mul ≫ φ := by
    rw [← S.chart_mul, ← Category.assoc, h1, Linear.smul_comp, Category.id_comp]
  have h := congrArg d.adjoint h2
  rw [← Complex.ofReal_mul, adjoint_realSmul, d.adjoint_comp, d.adjoint_comp,
    SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, d.adjoint_adjoint, Category.assoc] at h
  rw [← Complex.ofReal_mul]
  exact h

omit hβ in
/-- The cups agree up to the scale: `κ (μ^* η) = (μ_A^* η_A)(φ ⊗ φ)`. -/
theorem cup_eq :
    (S.scale : ℂ) • algCup d μ η =
      algCup d (gradedMul S.si.mul S.sj.mul) ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫
        (productChart η S.lam S.rho ⊗ₘ productChart η S.lam S.rho) := by
  set φ := productChart η S.lam S.rho
  have hu : ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫ φ = η := by
    rw [Category.assoc]; exact S.chart_unit
  have h : ((S.scale : ℂ) * S.scale) • ((((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫ φ) ≫ d.adjoint μ) =
      (S.scale : ℂ) • (((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫ d.adjoint (gradedMul S.si.mul S.sj.mul) ≫
        (φ ⊗ₘ φ)) := by
    rw [← Linear.comp_smul, adjoint_mul_eq S]
    simp only [Category.assoc]
    rw [reassoc_of% S.chart_gram, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul]
  rw [hu, ← smul_smul] at h
  have hκ : (S.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.scale_pos.ne'
  exact smul_right_injective _ hκ (by simpa only [algCup, Category.assoc] using h)

omit hβ in
/-- **The separability equation is carried by the chart**, its scalar divided by `κ²`. -/
theorem sepMor_eq {c : ℂ}
    (hA : sepMor d (gradedMul S.si.mul S.sj.mul) ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) =
      c • (d.adjoint ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)) ≫ ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)))) :
    sepMor d μ η = (c / ((S.scale : ℂ) * S.scale)) • (d.adjoint η ≫ η) := by
  set φ := productChart η S.lam S.rho
  set ηA := (λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit)
  have hu : ηA ≫ φ = η := by
    rw [Category.assoc]; exact S.chart_unit
  have hn := sepMor_natural d φ (S.scale : ℂ) S.chart_mul (cup_eq S)
  have h : ((S.scale : ℂ) * S.scale) • sepMor d μ η = c • (d.adjoint (ηA ≫ φ) ≫ (ηA ≫ φ)) := by
    have e : d.adjoint φ ≫ ((S.scale : ℂ) • (φ ≫ sepMor d μ η)) = ((S.scale : ℂ) * S.scale) • sepMor d μ η := by
      rw [Linear.comp_smul, ← Category.assoc, S.chart_cogram, Linear.smul_comp, Category.id_comp, smul_smul]
    rw [← e, hn, hA, Linear.smul_comp, Linear.comp_smul]
    simp only [d.adjoint_comp, Category.assoc]
  rw [hu] at h
  have hκ : ((S.scale : ℂ) * S.scale) ≠ 0 := by
    have : (S.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr S.scale_pos.ne'
    exact mul_ne_zero this this
  apply smul_right_injective _ hκ
  simp only
  rw [h, smul_smul, mul_div_cancel₀ _ hκ]

include S in
/-- **Separability from the supports** (Lemma 15.17). -/
theorem separable : ∃ c : ℂ, sepMor d μ η = c • (d.adjoint η ≫ η) := by
  obtain ⟨c, hc⟩ := S.sepMor_graded hβ
  exact ⟨_, S.sepMor_eq hc⟩

end SupportChart

end SymPlGH.Evaluation.Odd.Record
