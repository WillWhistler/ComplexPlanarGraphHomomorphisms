module

public import SymPlGH.Evaluation.Odd.Chains.DescendedProduct

/-!
# Averaging over the endomorphism algebra of the cut wire (Section 15)

Section 15: `Tr_M(r_n^* r_(n')) = h_R^(-1) <n, n'>_N`, and the Hilbert-Schmidt trace of the action is
`1/h` times the standard block trace.

For a special dagger Frobenius algebra `E` acting on `Y` and `Y'` the *average* of `G : Y ⟶ Y'` is
`Σ e₁ G e₂` over the coproduct `Σ e₁ ⊗ e₂` of the unit (`EndAlgebra.avgA`). For `E = M Mᵛ`:

* `EndAlgebra.snake_d`: the second snake identity of the normalised evaluation, from the right unit
  law of `E` and the cancellation of `M`.
* `EndAlgebra.avgA_of_linear`, `EndAlgebra.avgA_linear`: the average fixes `E`-linear maps and is
  `E`-linear.
* `EndAlgebra.cancel_avg`: the cancellation of `M` (the normalised partial trace over `M`) does not
  change under averaging. The proof removes a closed loop of the wire by the snake identity and
  `d d^* = 1`.
* `EndAlgebra.avgA_pre`, `EndAlgebra.avgA_post`: averaging commutes with `E`-linear maps.
* `EndAlgebra.avgA_transport`: across a host passage natural for the unit and coproduct of `E`,
  the average of `1_D ⊗ G` for the transported actions is `1_D` tensor the average of `G`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- **The second snake identity** of the normalised evaluation `d` and the unit of `E`, on `Mᵛ`. -/
theorem snake_d (hl : A.Laws) (he : A.EvNorm) :
    (ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫ (λ_ A.Md).hom =
      𝟙 A.Md := by
  apply A.whiskerLeft_injective he
  have h := hl.mul_unit
  have e : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul =
      A.M ◁ ((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
        (λ_ A.Md).hom) := by
    unfold mul; monoidal
  rw [e] at h
  rw [h, MonoidalCategory.whiskerLeft_id]

/-- The coproduct of the unit of `E`. -/
def copE : 𝟙_ C ⟶ (A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md) := A.unit ≫ d.adjoint A.mul

variable {A}

/-- **The average** of `G : Y ⟶ Y'` for actions `a`, `a'` of `E`: `Σ e₁ G e₂`. -/
def avgA {Y Y' : C} (a : (A.M ⊗ A.Md) ⊗ Y ⟶ Y) (a' : (A.M ⊗ A.Md) ⊗ Y' ⟶ Y') (G : Y ⟶ Y') :
    Y ⟶ Y' :=
  (λ_ Y).inv ≫ (A.copE ▷ Y) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫
    ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a'

/-- Averaging is compatible with precomposition by an intertwiner. -/
theorem avgA_pre {Y₀ Y Y' : C} {a₀ : (A.M ⊗ A.Md) ⊗ Y₀ ⟶ Y₀} {a : (A.M ⊗ A.Md) ⊗ Y ⟶ Y}
    (a' : (A.M ⊗ A.Md) ⊗ Y' ⟶ Y') (f : Y₀ ⟶ Y) (hf : a₀ ≫ f = ((A.M ⊗ A.Md) ◁ f) ≫ a)
    (G : Y ⟶ Y') : avgA a₀ a' (f ≫ G) = f ≫ avgA a a' G := by
  unfold avgA
  calc (λ_ Y₀).inv ≫ (A.copE ▷ Y₀) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y₀).hom ≫
        ((A.M ⊗ A.Md) ◁ (a₀ ≫ f ≫ G)) ≫ a'
      = (λ_ Y₀).inv ≫ (A.copE ▷ Y₀) ≫ (((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ◁ f) ≫
          (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
        rw [reassoc_of% hf]; monoidal
    _ = (λ_ Y₀).inv ≫ (𝟙_ C ◁ f) ≫ (A.copE ▷ Y) ≫
          (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
    _ = _ := by rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc]

/-- Averaging is compatible with postcomposition by an intertwiner. -/
theorem avgA_post {Y Y' Y'' : C} (a : (A.M ⊗ A.Md) ⊗ Y ⟶ Y) {a' : (A.M ⊗ A.Md) ⊗ Y' ⟶ Y'}
    {a'' : (A.M ⊗ A.Md) ⊗ Y'' ⟶ Y''} (g : Y' ⟶ Y'') (hg : a' ≫ g = ((A.M ⊗ A.Md) ◁ g) ≫ a'')
    (G : Y ⟶ Y') : avgA a a'' (G ≫ g) = avgA a a' G ≫ g := by
  unfold avgA
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, hg]


/-- **The average is `E`-linear** (the Frobenius law of `E`). -/
theorem avgA_linear (hl : A.Laws) {Y Y' : C} (a : (A.M ⊗ A.Md) ⊗ Y ⟶ Y)
    (a' : (A.M ⊗ A.Md) ⊗ Y' ⟶ Y')
    (a_assoc : (A.mul ▷ Y) ≫ a = (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫
      ((A.M ⊗ A.Md) ◁ a) ≫ a)
    (a'_assoc : (A.mul ▷ Y') ≫ a' = (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y').hom ≫
      ((A.M ⊗ A.Md) ◁ a') ≫ a')
    (G : Y ⟶ Y') : a ≫ avgA a a' G = ((A.M ⊗ A.Md) ◁ avgA a a' G) ≫ a' := by
  have cl := copUnit_left (A.toFrobenius hl)
  have cr := copUnit_right (A.toFrobenius hl)
  simp only [toFrobenius] at cl cr
  have ea : ((A.M ⊗ A.Md) ◁ a) ≫ a = (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).inv ≫
      (A.mul ▷ Y) ≫ a := by rw [a_assoc]; simp
  have ea' : ((A.M ⊗ A.Md) ◁ a') ≫ a' = (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y').inv ≫
      (A.mul ▷ Y') ≫ a' := by rw [a'_assoc]; simp
  have L : a ≫ avgA a a' G = (d.adjoint A.mul ▷ Y) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫
      ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
    calc a ≫ avgA a a' G
        = (λ_ ((A.M ⊗ A.Md) ⊗ Y)).inv ≫ (𝟙_ C ◁ a) ≫ (A.copE ▷ Y) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
          unfold avgA; rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
      _ = (λ_ ((A.M ⊗ A.Md) ⊗ Y)).inv ≫ (A.copE ▷ ((A.M ⊗ A.Md) ⊗ Y)) ≫
            (((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) ◁ a) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
          rw [MonoidalCategory.whisker_exchange_assoc]
      _ = (λ_ ((A.M ⊗ A.Md) ⊗ Y)).inv ≫ (A.copE ▷ ((A.M ⊗ A.Md) ⊗ Y)) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) ((A.M ⊗ A.Md) ⊗ Y)).hom ≫
            ((A.M ⊗ A.Md) ◁ (((A.M ⊗ A.Md) ◁ a) ≫ a)) ≫ ((A.M ⊗ A.Md) ◁ G) ≫ a' := by monoidal
      _ = (((λ_ (A.M ⊗ A.Md)).inv ≫ ((A.unit ≫ d.adjoint A.mul) ▷ (A.M ⊗ A.Md)) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).hom ≫ ((A.M ⊗ A.Md) ◁ A.mul)) ▷ Y) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
          rw [ea]; unfold copE; monoidal
      _ = _ := by rw [cl]
  have R : ((A.M ⊗ A.Md) ◁ avgA a a' G) ≫ a' = (d.adjoint A.mul ▷ Y) ≫
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
    calc ((A.M ⊗ A.Md) ◁ avgA a a' G) ≫ a'
        = ((A.M ⊗ A.Md) ◁ ((λ_ Y).inv ≫ (A.copE ▷ Y) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom)) ≫
            ((A.M ⊗ A.Md) ◁ ((A.M ⊗ A.Md) ◁ (a ≫ G))) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y').inv ≫ (A.mul ▷ Y') ≫ a' := by
          rw [← ea']; unfold avgA; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = ((A.M ⊗ A.Md) ◁ ((λ_ Y).inv ≫ (A.copE ▷ Y) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom)) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) ((A.M ⊗ A.Md) ⊗ Y)).inv ≫
            (A.mul ▷ ((A.M ⊗ A.Md) ⊗ Y)) ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
          rw [reassoc_of% (whisker_exchange_pair A.mul (a ≫ G))]
      _ = (((ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ (A.unit ≫ d.adjoint A.mul)) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫ (A.mul ▷ (A.M ⊗ A.Md))) ▷ Y) ≫
            (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y).hom ≫ ((A.M ⊗ A.Md) ◁ (a ≫ G)) ≫ a' := by
          unfold copE; monoidal
      _ = _ := by rw [cr]
  rw [L, R]

/-- **The cancellation of `M` is invariant under averaging** (the partial trace over `M` is that of
the trace of `E`): a closed loop of the wire is removed by the snake identity and `d d^* = 1`. -/
theorem cancel_avg (hl : A.Laws) (he : A.EvNorm) {X Y : C} (G : A.M ⊗ X ⟶ A.M ⊗ Y) :
    A.cancel (avgA (FrobeniusProbe.wireOn X) (FrobeniusProbe.wireOn Y) G) = A.cancel G := by
  set F : A.Md ⊗ (A.M ⊗ X) ⟶ Y := (λ_ (A.Md ⊗ (A.M ⊗ X))).inv ≫
    (d.adjoint A.ev ▷ (A.Md ⊗ (A.M ⊗ X))) ≫
    ((A.Md ⊗ A.M) ◁ ((α_ A.Md A.M X).inv ≫ (A.ev ▷ X) ≫ (λ_ X).hom)) ≫
    (α_ A.Md A.M X).hom ≫ (A.Md ◁ G) ≫ (α_ A.Md A.M Y).inv ≫ (A.ev ▷ Y) ≫ (λ_ Y).hom with hF
  have S := A.snake_d hl he
  have step1 : A.cancel (avgA (FrobeniusProbe.wireOn X) (FrobeniusProbe.wireOn Y) G) =
      (λ_ X).inv ≫ (d.adjoint A.ev ▷ X) ≫ (α_ A.Md A.M X).hom ≫
      (A.Md ◁ ((λ_ (A.M ⊗ X)).inv ≫ (A.unit ▷ (A.M ⊗ X)) ≫ (α_ A.M A.Md (A.M ⊗ X)).hom)) ≫
      ((A.Md ◁ (A.M ◁ F)) ≫ (α_ A.Md A.M Y).inv ≫ (A.ev ▷ Y)) ≫ (λ_ Y).hom := by
    rw [hF]
    unfold cancel avgA copE FrobeniusProbe.wireOn wireAct mul
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
      adjoint_associator_inv, d.adjoint_leftUnitor]
    monoidal
  have step2 : (A.Md ◁ (A.M ◁ F)) ≫ (α_ A.Md A.M Y).inv ≫ (A.ev ▷ Y) =
      (α_ A.Md A.M (A.Md ⊗ (A.M ⊗ X))).inv ≫ (A.ev ▷ (A.Md ⊗ (A.M ⊗ X))) ≫ (𝟙_ C ◁ F) :=
    whisker_exchange_pair A.ev F
  rw [step1, step2]
  have step3 : (λ_ X).inv ≫ (d.adjoint A.ev ▷ X) ≫ (α_ A.Md A.M X).hom ≫
      (A.Md ◁ ((λ_ (A.M ⊗ X)).inv ≫ (A.unit ▷ (A.M ⊗ X)) ≫ (α_ A.M A.Md (A.M ⊗ X)).hom)) ≫
      ((α_ A.Md A.M (A.Md ⊗ (A.M ⊗ X))).inv ≫ (A.ev ▷ (A.Md ⊗ (A.M ⊗ X))) ≫ (𝟙_ C ◁ F)) ≫
      (λ_ Y).hom =
      (λ_ X).inv ≫ (d.adjoint A.ev ▷ X) ≫ (α_ A.Md A.M X).hom ≫
      (((ρ_ A.Md).inv ≫ (A.Md ◁ A.unit) ≫ (α_ A.Md A.M A.Md).inv ≫ (A.ev ▷ A.Md) ≫
        (λ_ A.Md).hom) ▷ (A.M ⊗ X)) ≫ F := by monoidal
  rw [step3, S, MonoidalCategory.id_whiskerRight, Category.id_comp, hF]
  have ex : (d.adjoint A.ev ▷ (A.Md ⊗ (A.M ⊗ X))) ≫
      ((A.Md ⊗ A.M) ◁ ((α_ A.Md A.M X).inv ≫ (A.ev ▷ X) ≫ (λ_ X).hom)) =
      (𝟙_ C ◁ ((α_ A.Md A.M X).inv ≫ (A.ev ▷ X) ≫ (λ_ X).hom)) ≫ (d.adjoint A.ev ▷ X) :=
    (MonoidalCategory.whisker_exchange _ _).symm
  rw [reassoc_of% ex]
  have step4 : (λ_ X).inv ≫ (d.adjoint A.ev ▷ X) ≫ (α_ A.Md A.M X).hom ≫
      (λ_ (A.Md ⊗ (A.M ⊗ X))).inv ≫
      (𝟙_ C ◁ ((α_ A.Md A.M X).inv ≫ (A.ev ▷ X) ≫ (λ_ X).hom)) =
      (λ_ X).inv ≫ ((d.adjoint A.ev ≫ A.ev) ▷ X) ≫ (λ_ X).hom ≫ (λ_ X).inv := by monoidal
  rw [reassoc_of% step4, show d.adjoint A.ev ≫ A.ev = 𝟙 (𝟙_ C) from he]
  unfold cancel
  simp

/-- **Averaging across the host passage** (Section 15, the product, unit and dagger squares): for
the transported actions, the average of `1_D ⊗ G` is `1_D` tensor the average of `G`. -/
theorem avgA_transport (hl : A.Laws) {D : C} (c : Passage d (A.M ⊗ A.Md) D)
    (hunit : c.UnitFlip (A.toFrobenius hl)) (hcomul : ComulNatural (A.toFrobenius hl) c)
    {Z Z' : C} (a₀ : (A.M ⊗ A.Md) ⊗ Z ⟶ Z) (a₀' : (A.M ⊗ A.Md) ⊗ Z' ⟶ Z') (G : Z ⟶ Z') :
    avgA (transportRaw c a₀) (transportRaw c a₀') (D ◁ G) = D ◁ avgA a₀ a₀' G := by
  have p := DaggerModule.copUnit_pass (E := A.toFrobenius hl) c hunit hcomul
  simp only [toFrobenius] at p
  have u := c.unitary_right
  calc avgA (transportRaw c a₀) (transportRaw c a₀') (D ◁ G)
      = (((λ_ D).inv ≫ (A.copE ▷ D) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) D).hom ≫
          ((A.M ⊗ A.Md) ◁ c.map)) ▷ Z) ≫
          (α_ (A.M ⊗ A.Md) (D ⊗ (A.M ⊗ A.Md)) Z).hom ≫
          ((A.M ⊗ A.Md) ◁ (α_ D (A.M ⊗ A.Md) Z).hom) ≫
          ((A.M ⊗ A.Md) ◁ (D ◁ (a₀ ≫ G))) ≫
          (α_ (A.M ⊗ A.Md) D Z').inv ≫ (c.map ▷ Z') ≫ (α_ D (A.M ⊗ A.Md) Z').hom ≫
          (D ◁ a₀') := by
        unfold avgA transportRaw; monoidal
    _ = (((ρ_ D).inv ≫ (D ◁ A.copE) ≫ (α_ D (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫
          (d.adjoint c.map ▷ (A.M ⊗ A.Md)) ≫ (α_ (A.M ⊗ A.Md) D (A.M ⊗ A.Md)).hom) ▷ Z) ≫
          (α_ (A.M ⊗ A.Md) (D ⊗ (A.M ⊗ A.Md)) Z).hom ≫
          ((A.M ⊗ A.Md) ◁ (α_ D (A.M ⊗ A.Md) Z).hom) ≫
          ((A.M ⊗ A.Md) ◁ (D ◁ (a₀ ≫ G))) ≫
          (α_ (A.M ⊗ A.Md) D Z').inv ≫ (c.map ▷ Z') ≫ (α_ D (A.M ⊗ A.Md) Z').hom ≫
          (D ◁ a₀') := by unfold copE; rw [p]
    _ = (((ρ_ D).inv ≫ (D ◁ A.copE)) ▷ Z) ≫ (α_ D ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) Z).hom ≫
          (D ◁ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Z).hom) ≫
          (α_ D (A.M ⊗ A.Md) ((A.M ⊗ A.Md) ⊗ Z)).inv ≫
          (d.adjoint c.map ▷ ((A.M ⊗ A.Md) ⊗ Z)) ≫ (((A.M ⊗ A.Md) ⊗ D) ◁ (a₀ ≫ G)) ≫
          (c.map ▷ Z') ≫ (α_ D (A.M ⊗ A.Md) Z').hom ≫ (D ◁ a₀') := by monoidal
    _ = (((ρ_ D).inv ≫ (D ◁ A.copE)) ▷ Z) ≫ (α_ D ((A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md)) Z).hom ≫
          (D ◁ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Z).hom) ≫
          (α_ D (A.M ⊗ A.Md) ((A.M ⊗ A.Md) ⊗ Z)).inv ≫
          ((D ⊗ (A.M ⊗ A.Md)) ◁ (a₀ ≫ G)) ≫
          ((d.adjoint c.map ≫ c.map) ▷ Z') ≫ (α_ D (A.M ⊗ A.Md) Z').hom ≫ (D ◁ a₀') := by
        rw [← MonoidalCategory.whisker_exchange_assoc]
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = D ◁ avgA a₀ a₀' G := by
        rw [u, MonoidalCategory.id_whiskerRight, Category.id_comp]
        unfold avgA; monoidal

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
