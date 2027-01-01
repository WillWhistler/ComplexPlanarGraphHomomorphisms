module

public import SymPlGH.Literature.CompactOpeningComposition
public import SymPlGH.Literature.NeutralReconstructionGroup

/-!
# The scalar coend of a braided fibre

For the compact-opening coend with both functors equal to the fibre,
the endomorphisms of the tensor unit form the algebra of matrix
coefficients. Balancing gives naturality and the fibre tensorator gives
the product of two coefficients.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.NeutralReconstruction.CoordinateAlgebra

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (η δ)
open Functor.Monoidal (ε_η η_ε μ_δ δ_μ)
open ModuleCat.MonoidalCategory
open scoped TensorProduct

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (F : C ⥤ ModuleCat.{0} ℂ)

section Monoidal

variable [F.Monoidal]

/-- Endomorphisms of the tensor unit in the scalar coend of the fibre. -/
abbrev Algebra := End ((CompactOpening.inclusion F F).obj (𝟙_ (ModuleCat.{0} ℂ)))

/-- The covector as a coend coefficient, with the unit factor suppressed by the unitor. -/
def coefficientHom {X : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ) :
    F.obj X ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
  (ρ_ (F.obj X)).hom ≫ ModuleCat.ofHom l

omit [MonoidalCategory C] [F.Monoidal] in
/-- A pure tensor in the unit factor acts by its scalar. -/
@[simp]
theorem coefficientHom_tmul {X : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ)
    (x : F.obj X) (r : ℂ) : coefficientHom F l (x ⊗ₜ[ℂ] r) = r * l x := by
  change l (r • x) = _
  rw [map_smul, smul_eq_mul]

omit [MonoidalCategory C] [F.Monoidal] in
theorem coefficientHom_add {X : C} (l m : (F.obj X : Type) →ₗ[ℂ] ℂ) :
    coefficientHom F (l + m) = coefficientHom F l + coefficientHom F m := by
  rw [coefficientHom, coefficientHom, coefficientHom, ModuleCat.ofHom_add, Preadditive.comp_add]

omit [MonoidalCategory C] [F.Monoidal] in
theorem coefficientHom_smul {X : C} (r : ℂ) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) :
    coefficientHom F (r • l) = r • coefficientHom F l := by
  simp only [coefficientHom, show ModuleCat.ofHom (r • l) = r • ModuleCat.ofHom l from rfl, Linear.comp_smul]

/-- The class of a covector and a vector in one fibre, linear in both. -/
def coefficient (X : C) : ((F.obj X : Type) →ₗ[ℂ] ℂ) →ₗ[ℂ] (F.obj X : Type) →ₗ[ℂ] Algebra F :=
  LinearMap.mk₂ ℂ (fun l x => End.of (CompactOpening.of X (coefficientHom F l) x))
    (by intro l m x; apply End.ext
        change CompactOpening.of X (coefficientHom F (l + m)) x = _
        rw [coefficientHom_add, CompactOpening.of_add_left]; rfl)
    (by intro r l x; apply End.ext
        change CompactOpening.of X (coefficientHom F (r • l)) x = _
        rw [coefficientHom_smul, CompactOpening.of_smul_left]; rfl)
    (by intro l x y; apply End.ext; exact CompactOpening.of_add_right X (coefficientHom F l) x y)
    (by intro r l x; apply End.ext; exact CompactOpening.of_smul_right X r (coefficientHom F l) x)

/-- The coefficient of `l` at `x`, viewed as a morphism, is the compact opening of `X` with
    `coefficientHom F l` at `x`. -/
@[simp]
theorem coefficient_asHom (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (x : F.obj X) :
    (coefficient F X l x).asHom = CompactOpening.of X (coefficientHom F l) x := rfl

/-- The coefficient map is surjective. -/
theorem coefficientHom_surjective (X : C) : Function.Surjective (coefficientHom F (X := X)) := by
  intro s
  refine ⟨((ρ_ (F.obj X)).inv ≫ s).hom, ?_⟩
  simp [coefficientHom]

/-- Suppressing the unit factor is a linear equivalence on covectors. -/
def coefficientHomEquiv (X : C) : ((F.obj X : Type) →ₗ[ℂ] ℂ) ≃ₗ[ℂ]
    (F.obj X ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ)) :=
  LinearEquiv.ofBijective
    { toFun := coefficientHom F
      map_add' := coefficientHom_add F
      map_smul' := coefficientHom_smul F }
    ⟨by
      intro l m eq
      ext v : 1
      have value := congrArg (fun a : F.obj X ⊗ 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) =>
        a (v ⊗ₜ[ℂ] (1 : ℂ))) eq
      change coefficientHom F l (v ⊗ₜ[ℂ] (1 : ℂ)) = coefficientHom F m (v ⊗ₜ[ℂ] (1 : ℂ)) at value
      simpa only [coefficientHom_tmul, one_mul] using value,
      coefficientHom_surjective F X⟩

/-- The coefficient equivalence sends a covector `l` to `coefficientHom F l`. -/
@[simp]
theorem coefficientHomEquiv_apply (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) :
    coefficientHomEquiv F X l = coefficientHom F l := rfl

/-- Every scalar coend element is built by adding its pure coefficients. -/
theorem coefficient_induction {P : Algebra F → Prop} (a : Algebra F)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (pure : ∀ (X : C) (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (x : F.obj X), P (coefficient F X l x)) : P a := by
  rcases a with ⟨f⟩
  induction f using CompactOpening.hom_induction with
  | zero => exact zero
  | add f g hf hg => exact add (End.of f) (End.of g) hf hg
  | pure X a x =>
    obtain ⟨l, rfl⟩ := coefficientHom_surjective F X a
    exact pure X l x

omit [MonoidalCategory C] [F.Monoidal] in
/-- The coefficient map is compatible with morphisms. -/
theorem coefficientHom_comp {X Y : C} (f : X ⟶ Y) (l : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    (F.map f ▷ 𝟙_ (ModuleCat.{0} ℂ)) ≫ coefficientHom F l = coefficientHom F (l.comp (F.map f).hom) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v z
  change coefficientHom F l (F.map f v ⊗ₜ[ℂ] z) = coefficientHom F (l.comp (F.map f).hom) (v ⊗ₜ[ℂ] z)
  rw [coefficientHom_tmul, coefficientHom_tmul]
  rfl

/-- The coend balancing relation, expressed on fibre vectors and covectors. -/
theorem coefficient_natural {X Y : C} (f : X ⟶ Y) (l : (F.obj Y : Type) →ₗ[ℂ] ℂ) (x : F.obj X) :
    coefficient F Y l (F.map f x) = coefficient F X (l.comp (F.map f).hom) x := by
  apply End.ext
  simp only [coefficient_asHom]
  rw [← CompactOpening.of_balance f, coefficientHom_comp]

/-- The tensor covector, transported back along the inverse fibre tensorator. -/
def tensorCovector {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    (F.obj (X ⊗ Y) : Type) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map l m ∘ₗ (δ F X Y).hom

/-- The tensor covector of `l` and `m` takes the image of `x ⊗ y` to `l x * m y`. -/
@[simp]
theorem tensorCovector_tensor {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ) (m : (F.obj Y : Type) →ₗ[ℂ] ℂ)
    (x : F.obj X) (y : F.obj Y) : tensorCovector F l m (μ F X Y (x ⊗ₜ[ℂ] y)) = l x * m y := by
  have back : δ F X Y (μ F X Y (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y :=
    congrArg (fun a : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y => a (x ⊗ₜ[ℂ] y)) (μ_δ F X Y)
  change (TensorProduct.lid ℂ ℂ) (TensorProduct.map l m (δ F X Y (μ F X Y (x ⊗ₜ[ℂ] y)))) = _
  rw [back, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- Composition of coefficients is the tensor coefficient. -/
theorem compositionCoefficient_tensor {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ)
    (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    CompactOpening.compositionCoefficient (coefficientHom F m) (coefficientHom F l) =
      coefficientHom F (tensorCovector F l m) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro v z
  have forth : μ F X Y (δ F X Y v) = v :=
    congrArg (fun a : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y) => a v) (δ_μ F X Y)
  change (CompactOpening.compositionCoefficient (coefficientHom F m) (coefficientHom F l)) (v ⊗ₜ[ℂ] z) =
    coefficientHom F (tensorCovector F l m) (v ⊗ₜ[ℂ] z)
  rw [← forth]
  generalize δ F X Y v = w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ e₁ e₂ => simp only [map_add, TensorProduct.add_tmul, e₁, e₂]
  | tmul x y =>
    have back : δ F X Y (μ F X Y (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y :=
      congrArg (fun a : F.obj X ⊗ F.obj Y ⟶ F.obj X ⊗ F.obj Y => a (x ⊗ₜ[ℂ] y)) (μ_δ F X Y)
    change coefficientHom F l ((F.obj X ◁ coefficientHom F m)
      ((α_ (F.obj X) (F.obj Y) (𝟙_ (ModuleCat.{0} ℂ))).hom
        (δ F X Y (μ F X Y (x ⊗ₜ[ℂ] y)) ⊗ₜ[ℂ] z))) = _
    rw [back]
    change coefficientHom F l (x ⊗ₜ[ℂ] coefficientHom F m (y ⊗ₜ[ℂ] z)) = _
    rw [coefficientHom_tmul, coefficientHom_tmul, coefficientHom_tmul, tensorCovector_tensor]
    ring

/-- Multiplication is the tensor product of matrix coefficients. -/
theorem coefficient_mul {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ)
    (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) (x : F.obj X) (y : F.obj Y) :
    coefficient F X l x * coefficient F Y m y =
      coefficient F (X ⊗ Y) (tensorCovector F l m) (μ F X Y (x ⊗ₜ[ℂ] y)) := by
  apply End.ext
  change CompactOpening.comp (CompactOpening.of Y (coefficientHom F m) y)
    (CompactOpening.of X (coefficientHom F l) x) = _
  rw [CompactOpening.comp_of, CompactOpening.compPure, compositionCoefficient_tensor]
  rfl

end Monoidal

section Braided

variable [BraidedCategory C] [F.Braided]

/-- The fibre functor sends the braiding to the swap of tensor factors. -/
theorem braiding_tensor {X Y : C} (x : F.obj X) (y : F.obj Y) :
    F.map (β_ X Y).hom (μ F X Y (x ⊗ₜ[ℂ] y)) = μ F Y X (y ⊗ₜ[ℂ] x) := by
  have eq := congrArg (fun a : F.obj X ⊗ F.obj Y ⟶ F.obj (Y ⊗ X) => a (x ⊗ₜ[ℂ] y))
    (Functor.LaxBraided.braided (F := F) X Y)
  exact eq

/-- The tensor covector is compatible with the braiding. -/
theorem tensorCovector_braiding {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ)
    (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) :
    (tensorCovector F m l).comp (F.map (β_ X Y).hom).hom = tensorCovector F l m := by
  ext v : 1
  have forth : μ F X Y (δ F X Y v) = v :=
    congrArg (fun a : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y) => a v) (δ_μ F X Y)
  rw [← forth]
  generalize δ F X Y v = w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ e₁ e₂ => simp only [map_add, e₁, e₂]
  | tmul x y =>
    change tensorCovector F m l (F.map (β_ X Y).hom (μ F X Y (x ⊗ₜ[ℂ] y))) = _
    rw [braiding_tensor, tensorCovector_tensor, tensorCovector_tensor, mul_comm]

theorem coefficients_commute {X Y : C} (l : (F.obj X : Type) →ₗ[ℂ] ℂ)
    (m : (F.obj Y : Type) →ₗ[ℂ] ℂ) (x : F.obj X) (y : F.obj Y) :
    coefficient F X l x * coefficient F Y m y = coefficient F Y m y * coefficient F X l x := by
  rw [coefficient_mul, coefficient_mul, ← braiding_tensor F x y, coefficient_natural, tensorCovector_braiding]

/-- The scalar coend is commutative by balancing along the source braiding. -/
instance : CommRing (Algebra F) where
  toRing := inferInstanceAs (Ring (Algebra F))
  mul_comm f g := by
    induction f using coefficient_induction F with
    | zero => rw [zero_mul, mul_zero]
    | add f f' hf hf' => rw [add_mul, mul_add, hf, hf']
    | pure X l x =>
      induction g using coefficient_induction F with
      | zero => rw [mul_zero, zero_mul]
      | add g g' hg hg' => rw [mul_add, add_mul, hg, hg']
      | pure Y m y => exact coefficients_commute F l m x y

end Braided

end SymPlGH.NeutralReconstruction.CoordinateAlgebra
