module

public import SymPlGH.Evaluation.Symmetric.SeparabilityFibre
public import SymPlGH.Tensor.Symmetry.Twist
public import SymPlGH.Literature.CompactOpeningPointCutCoherence

/-!
# The loops of an algebra with a product chart from two supports

Lemma 15.17 (`φ` pairs blocks of equal size; the product chart
`End_R(Y) = U' (x)_R T_i` of the two exterior actions, its inverse the adjoint up to the Gram; standard bends: the
contractions are ordinary positive traces; the left and right dimensions of `Y` are `d_B`).

In a symmetric monoidal dagger category with unitary symmetry, let `(H, μ, η)` be an algebra object and let
`T_i`, `T_j` be algebra objects whose loops are standard, `μ_x μ_x^* = δ_x` and `η_x^* η_x = δ_x`
(`SupportAlgebra`). A product chart (`SupportChart`) is the map `φ = λ (1 ⊗ ρ(η ⊗ 1)) : T_i ⊗ T_j → H` of a left
action `λ` of `T_i` and a right action `ρ` of `T_j` on `H`, an isomorphism of algebras from the graded tensor
product (the product `tensorμ ≫ (μ_i ⊗ μ_j)`) that is unitary up to a scale `κ`: `φ φ^* = κ = φ^* φ`.

* `SupportChart.loop_eq`: `μ μ^* = (δ_i δ_j / κ) · 1`;
* `SupportChart.unitNorm_eq`: `η^* η = κ δ_i δ_j`.

So the two loops of `H` agree exactly when `κ = 1`, which is the equal size of corresponding blocks of the two
supports (`LetterSupports`, Lemma 15.17); then both loops are `δ_i δ_j = d_B` (`LetterSupports.loop`,
`LetterSupports.unitNorm`). At `κ = 2`, `δ_i = δ_j = 1` the loops are `1/2` and `2`: the piece `ℂ^{1×2}` between
blocks of sizes one and two.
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

section Helpers

variable (d : MonoidalDagger C)

omit [SymmetricCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a real multiple is the real multiple of the adjoint. -/
theorem adjoint_realSmul {X Y : C} (r : ℝ) (f : X ⟶ Y) : d.adjoint ((r : ℂ) • f) = (r : ℂ) • d.adjoint f := by
  rw [map_smulₛₗ, Complex.conj_ofReal]

omit [SymmetricCategory C] in
/-- The tensor product of scalar multiples of identities is the product scalar times the identity.
-/
theorem smul_id_tensorHom_smul_id (X Y : C) (a b : ℂ) :
    ((a • 𝟙 X) ⊗ₘ (b • 𝟙 Y)) = (a * b) • 𝟙 (X ⊗ Y) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul, mul_comm]

/-- **The symmetry being unitary, so is `tensorμ`**: its adjoint is `tensorδ`. -/
theorem adjoint_tensorμ (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv) (X₁ X₂ Y₁ Y₂ : C) :
    d.adjoint (tensorμ X₁ X₂ Y₁ Y₂) = tensorδ X₁ X₂ Y₁ Y₂ := by
  simp only [tensorμ, tensorδ, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_associator_inv, hβ, Category.assoc]

end Helpers

variable (d : MonoidalDagger C)

/-- **A support algebra with standard loops** (Section 15): an algebra object `(T, μ, η)` with
`μ μ^* = δ = η^* η`, separable in the sense of Lemma 15.21 (the separability morphism is a multiple of the projection
onto the unit). -/
structure SupportAlgebra (T : C) (δ : ℝ) where
  mul : T ⊗ T ⟶ T
  unit : 𝟙_ C ⟶ T
  pos : 0 < δ
  loop : d.adjoint mul ≫ mul = (δ : ℂ) • 𝟙 T
  unitNorm : unit ≫ d.adjoint unit = (δ : ℂ) • 𝟙 (𝟙_ C)
  sep : ∃ c : ℂ, sepMor d mul unit = c • (d.adjoint unit ≫ unit)

/-- **The product chart of a left and a right action** (Lemma 15.17): `x ⊗ y ↦ λ(x ⊗ ρ(η ⊗ y))`. -/
def productChart {Ti Tj H : C} (η : 𝟙_ C ⟶ H) (lam : Ti ⊗ H ⟶ H) (rho : H ⊗ Tj ⟶ H) : Ti ⊗ Tj ⟶ H :=
  (Ti ◁ ((λ_ Tj).inv ≫ (η ▷ Tj) ≫ rho)) ≫ lam

/-- The product of the graded tensor product of two algebra objects. -/
def gradedMul {Ti Tj : C} (mi : Ti ⊗ Ti ⟶ Ti) (mj : Tj ⊗ Tj ⟶ Tj) : (Ti ⊗ Tj) ⊗ (Ti ⊗ Tj) ⟶ Ti ⊗ Tj :=
  tensorμ Ti Tj Ti Tj ≫ (mi ⊗ₘ mj)

/-- **A product chart of an algebra from two supports** (Lemma 15.17): support algebras `T_i`, `T_j` with standard
loops `δ_i`, `δ_j`, a left action of `T_i` and a right action of `T_j` on `H`, whose product chart is an isomorphism
of algebras from the graded tensor product, unitary up to the scale `κ` (its inverse is the adjoint over the
Gram `κ`). -/
structure SupportChart {H : C} (μ : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) where
  Ti : C
  Tj : C
  δi : ℝ
  δj : ℝ
  si : SupportAlgebra d Ti δi
  sj : SupportAlgebra d Tj δj
  lam : Ti ⊗ H ⟶ H
  rho : H ⊗ Tj ⟶ H
  scale : ℝ
  scale_pos : 0 < scale
  chart_mul : (productChart η lam rho ⊗ₘ productChart η lam rho) ≫ μ =
    gradedMul si.mul sj.mul ≫ productChart η lam rho
  chart_unit : (λ_ (𝟙_ C)).inv ≫ (si.unit ⊗ₘ sj.unit) ≫ productChart η lam rho = η
  chart_gram : productChart η lam rho ≫ d.adjoint (productChart η lam rho) = (scale : ℂ) • 𝟙 _
  chart_cogram : d.adjoint (productChart η lam rho) ≫ productChart η lam rho = (scale : ℂ) • 𝟙 _

/-- **The supports of a letter algebra** (Section 15): a product chart whose scale is one, which is
the equal size of corresponding blocks of the two supports, and whose standard loops multiply to `d_B`. -/
structure LetterSupports {H : C} (μ : H ⊗ H ⟶ H) (η : 𝟙_ C ⟶ H) (dB : ℝ) extends SupportChart d μ η where
  equal_sizes : scale = 1
  dim : δi * δj = dB

namespace SupportChart

variable {d} {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} (S : SupportChart d μ η)
  (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
include hβ

/-- The loop of the graded tensor product: `μ_A μ_A^* = δ_i δ_j`. -/
theorem gradedMul_loop :
    d.adjoint (gradedMul S.si.mul S.sj.mul) ≫ gradedMul S.si.mul S.sj.mul =
      ((S.δi : ℂ) * S.δj) • 𝟙 _ := by
  rw [gradedMul, d.adjoint_comp, SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, adjoint_tensorμ d hβ,
    Category.assoc, tensorδ_tensorμ_assoc, MonoidalCategory.tensorHom_comp_tensorHom, S.si.loop, S.sj.loop,
    smul_id_tensorHom_smul_id]

/-- **The loop of the product**: `μ μ^* = (δ_i δ_j / κ) · 1`. -/
theorem loop_eq : d.adjoint μ ≫ μ = (((S.δi * S.δj / S.scale : ℝ)) : ℂ) • 𝟙 H := by
  set φ := productChart η S.lam S.rho
  set κ : ℂ := (S.scale : ℂ) with hκdef
  have hκ : κ ≠ 0 := Complex.ofReal_ne_zero.mpr S.scale_pos.ne'
  have h1 : (d.adjoint φ ⊗ₘ d.adjoint φ) ≫ (φ ⊗ₘ φ) = (κ * κ) • 𝟙 _ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, S.chart_cogram, smul_id_tensorHom_smul_id]
  have h2 : (κ * κ) • μ = (d.adjoint φ ⊗ₘ d.adjoint φ) ≫ gradedMul S.si.mul S.sj.mul ≫ φ := by
    rw [← S.chart_mul, ← Category.assoc, h1, Linear.smul_comp, Category.id_comp]
  have h3 : (κ * κ) • d.adjoint μ = d.adjoint φ ≫ d.adjoint (gradedMul S.si.mul S.sj.mul) ≫ (φ ⊗ₘ φ) := by
    have h := congrArg d.adjoint h2
    rw [← Complex.ofReal_mul, adjoint_realSmul, d.adjoint_comp, d.adjoint_comp,
      SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom, d.adjoint_adjoint, Category.assoc] at h
    rw [← Complex.ofReal_mul]
    exact h
  have h4 : ((κ * κ) * (κ * κ)) • (d.adjoint μ ≫ μ) = ((κ * κ) * (S.δi * S.δj) * κ) • 𝟙 H := by
    rw [← smul_smul, ← Linear.comp_smul, ← Linear.smul_comp, h3, h2]
    have e1 : (φ ⊗ₘ φ) ≫ (d.adjoint φ ⊗ₘ d.adjoint φ) = (κ * κ) • 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, S.chart_gram, smul_id_tensorHom_smul_id]
    simp only [Category.assoc]
    rw [reassoc_of% e1, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
      ← Category.assoc (d.adjoint (gradedMul _ _)), gradedMul_loop S hβ, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, S.chart_cogram, smul_smul, smul_smul]
  have hne : ((κ * κ) * (κ * κ)) ≠ 0 := by simp [hκ]
  have h5 : ((κ * κ) * (κ * κ)) • (d.adjoint μ ≫ μ) =
      ((κ * κ) * (κ * κ)) • ((((S.δi * S.δj / S.scale : ℝ)) : ℂ) • 𝟙 H) := by
    rw [h4, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [hκdef]
    push_cast
    field_simp
  exact smul_right_injective _ hne h5

omit hβ in
/-- **The squared norm of the unit**: `η^* η = κ δ_i δ_j`. -/
theorem unitNorm_eq : η ≫ d.adjoint η = (((S.scale * (S.δi * S.δj) : ℝ)) : ℂ) • 𝟙 (𝟙_ C) := by
  have h : ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit) ≫ productChart η S.lam S.rho) ≫
      d.adjoint ((λ_ (𝟙_ C)).inv ≫ (S.si.unit ⊗ₘ S.sj.unit) ≫ productChart η S.lam S.rho) =
      (((S.scale * (S.δi * S.δj) : ℝ)) : ℂ) • 𝟙 (𝟙_ C) := by
    simp only [d.adjoint_comp, Category.assoc, SymPlGH.CompactOpening.MonoidalDagger.adjoint_tensorHom,
      SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_leftUnitor_inv]
    rw [reassoc_of% S.chart_gram, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.comp_smul,
      ← Category.assoc (S.si.unit ⊗ₘ S.sj.unit), MonoidalCategory.tensorHom_comp_tensorHom, S.si.unitNorm,
      S.sj.unitNorm, smul_id_tensorHom_smul_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
      Iso.inv_hom_id, smul_smul]
    push_cast
    ring_nf
  rwa [S.chart_unit] at h

end SupportChart

namespace LetterSupports

variable {d} {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} {dB : ℝ} (S : LetterSupports d μ η dB)
  (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
include S hβ

/-- **The loop of the product is `d_B`** (Section 15). -/
theorem loop : d.adjoint μ ≫ μ = (dB : ℂ) • 𝟙 H := by
  rw [SupportChart.loop_eq S.toSupportChart hβ, S.equal_sizes, div_one, S.dim]

omit hβ in
/-- **The squared norm of the unit is `d_B`** (Section 15). -/
theorem unitNorm : η ≫ d.adjoint η = (dB : ℂ) • 𝟙 (𝟙_ C) := by
  rw [SupportChart.unitNorm_eq S.toSupportChart, S.equal_sizes, one_mul, S.dim]

end LetterSupports

end SymPlGH.Evaluation.Odd.Record
