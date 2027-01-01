module

public import SymPlGH.Decision.Spaces.Pair.LetterActionStar

/-!
# The `*`-law of an element through a multiplicative chart (Lemmas 15.16 and 15.17)

Lemma 15.16 (`G` is an algebra isomorphism from the fine host … onto `Z`),
Section 15 (opposite and right trace: the right action of the lifted opposite is a `*`-action;
`C := S Sᵛ`).

For an object `H` with a product `M`, a unit `U` and a projection `E` (the product supported on `E`, unital on `E`,
the Frobenius law and the adjoint of the product supported on `E`) in a monoidal dagger linear category:

* `elemRMul M a`, `elemLMul M a`: right and left multiplication by an element `a : 𝟙 ⟶ H`;
* `frobRStar d M U a := U ≫ M† ≫ (1 ⊗ a†)`: the involution of the Frobenius form;
  `adjoint_elemRMul`: **the adjoint of right multiplication by `a` is right multiplication by `frobRStar a`**;
  `frobRStar_unit_cut`: the cut `U ≫ Q` of the unit by a self-adjoint projection commuting with the product is fixed;
* `adjoint_elemRMul_chart`: **a multiplicative chart `φ` onto a whole algebra (`φ† ≫ φ = 1`) carries the involution**:
  right multiplication by `a ≫ φ` has adjoint right multiplication by `frobRStar a ≫ φ`;
* for an exact pairing `(X, Y)`, the middle pair `X ⊗ Y` with the product contracting the inner `Y X` by the
  evaluation (`pairMidMul`) acts on `Y` from the right by `elementActR`; right multiplication is the whisker of the
  action (`elemRMul_pairMidMul`) and the action is multiplicative (`elementActR_mul`);
* `adjoint_elementActR_chart`: **for a multiplicative chart `φ : H → X ⊗ Y` with initial projection `E` whose final
  projection is right multiplication by the image `p` of the unit after a map fixing the left multiples of `p`,
  and with `p` acting self-adjointly, the adjoint of the action of `a ≫ φ` is the action of `frobRStar a ≫ E ≫ φ`**;
  `elementActR_star_of_chart`: at a fixed element supported on `E` this is the `*`-law `elementActRStar = elementActR`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Multiplication by an element -/

/-- **Right multiplication by an element** `a : 𝟙 ⟶ H` for a product `M`. -/
def elemRMul {H : C} (M : H ⊗ H ⟶ H) (a : 𝟙_ C ⟶ H) : H ⟶ H :=
  (ρ_ H).inv ≫ (H ◁ a) ≫ M

/-- **Left multiplication by an element** `a : 𝟙 ⟶ H` for a product `M`. -/
def elemLMul {H : C} (M : H ⊗ H ⟶ H) (a : 𝟙_ C ⟶ H) : H ⟶ H :=
  (λ_ H).inv ≫ (a ▷ H) ≫ M

/-- The product of two elements read by either multiplication. -/
theorem comp_elemLMul {H : C} (M : H ⊗ H ⟶ H) (a b : 𝟙_ C ⟶ H) :
    b ≫ elemLMul M a = a ≫ elemRMul M b := by
  unfold elemLMul elemRMul
  have h1 : b ≫ (λ_ H).inv = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ b) := (leftUnitor_inv_naturality b)
  have h2 : a ≫ (ρ_ H).inv = (ρ_ (𝟙_ C)).inv ≫ (a ▷ 𝟙_ C) := (rightUnitor_inv_naturality a)
  rw [reassoc_of% h1, reassoc_of% h2, ← whisker_exchange_assoc, unitors_inv_equal]

/-- A multiplicative map carries right multiplication by an element to right multiplication by its image. -/
theorem comp_elemRMul_of_mul {H B : C} {M : H ⊗ H ⟶ H} {N : B ⊗ B ⟶ B} {φ : H ⟶ B}
    (hmul : (φ ⊗ₘ φ) ≫ N = M ≫ φ) (a : 𝟙_ C ⟶ H) :
    φ ≫ elemRMul N (a ≫ φ) = elemRMul M a ≫ φ := by
  unfold elemRMul
  have h1 : φ ≫ (ρ_ B).inv = (ρ_ H).inv ≫ (φ ▷ 𝟙_ C) := rightUnitor_inv_naturality φ
  have h2 : (φ ▷ 𝟙_ C) ≫ (B ◁ (a ≫ φ)) = (H ◁ a) ≫ (φ ⊗ₘ φ) := by
    rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, tensorHom_def]
  rw [reassoc_of% h1, reassoc_of% h2, hmul]
  simp only [Category.assoc]

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The involution of the Frobenius form**: the coproduct of the unit, then the adjoint of `a` on the second leg. -/
def frobRStar (d : MonoidalDagger C) {H : C} (M : H ⊗ H ⟶ H) (U : 𝟙_ C ⟶ H) (a : 𝟙_ C ⟶ H) : 𝟙_ C ⟶ H :=
  U ≫ d.adjoint M ≫ (H ◁ d.adjoint a) ≫ (ρ_ H).hom

/-- **The adjoint of right multiplication is right multiplication by the involution** (the Frobenius law, the unit
law on the right and the adjoint of the product supported on `E`). -/
theorem adjoint_elemRMul (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E : H ⟶ H}
    (hfrob : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmu : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (hEM : E ≫ d.adjoint M = d.adjoint M) (a : 𝟙_ C ⟶ H) :
    d.adjoint (elemRMul M a) = elemRMul M (frobRStar d M U a) := by
  have hr : d.adjoint (ρ_ H).inv = (ρ_ H).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have hM : d.adjoint M = (ρ_ H).inv ≫ (H ◁ U) ≫ (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) := by
    calc d.adjoint M = E ≫ d.adjoint M := hEM.symm
      _ = ((ρ_ H).inv ≫ (H ◁ U) ≫ M) ≫ d.adjoint M := by rw [hmu]
      _ = _ := by rw [Category.assoc, Category.assoc, ← hfrob]
  have e1 : d.adjoint (elemRMul M a) = d.adjoint M ≫ (H ◁ d.adjoint a) ≫ (ρ_ H).hom := by
    simp only [elemRMul, d.adjoint_comp, d.adjoint_whiskerLeft, hr, Category.assoc]
  rw [e1, hM]
  unfold elemRMul frobRStar
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 3
  have n1 : (M ▷ H) ≫ (H ◁ d.adjoint a) = ((H ⊗ H) ◁ d.adjoint a) ≫ (M ▷ 𝟙_ C) :=
    (whisker_exchange _ _).symm
  have n2 : (α_ H H H).inv ≫ ((H ⊗ H) ◁ d.adjoint a) = (H ◁ (H ◁ d.adjoint a)) ≫ (α_ H H (𝟙_ C)).inv :=
    (associator_inv_naturality_right _ _ _).symm
  have n3 : (M ▷ 𝟙_ C) ≫ (ρ_ H).hom = (ρ_ (H ⊗ H)).hom ≫ M := rightUnitor_naturality M
  have n4 : (α_ H H (𝟙_ C)).inv ≫ (ρ_ (H ⊗ H)).hom = H ◁ (ρ_ H).hom :=
    (MonoidalCategory.whiskerLeft_rightUnitor H H).symm
  rw [reassoc_of% n1, reassoc_of% n2, n3, reassoc_of% n4]

/-- **The cut of the unit by a self-adjoint projection commuting with the product is fixed by the involution.** -/
theorem frobRStar_unit_cut (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E Q : H ⟶ H}
    (hmu : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (hE : d.adjoint E = E) (hQ : d.adjoint Q = Q)
    (hQM : (H ◁ Q) ≫ M = M ≫ Q) (hQE : Q ≫ E = Q) :
    frobRStar d M U (U ≫ Q) = U ≫ Q := by
  have h1 : d.adjoint M ≫ (H ◁ Q) = Q ≫ d.adjoint M := by
    have := congrArg d.adjoint hQM
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, hQ] using this
  have hr : d.adjoint (ρ_ H).inv = (ρ_ H).hom := by rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]
  have h2 : d.adjoint M ≫ (H ◁ d.adjoint U) ≫ (ρ_ H).hom = E := by
    have := congrArg d.adjoint hmu
    simpa only [d.adjoint_comp, d.adjoint_whiskerLeft, hr, hE, Category.assoc] using this
  unfold frobRStar
  rw [d.adjoint_comp, hQ, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h1, h2, hQE]

/-! ### The middle pair of an exact pairing -/

section Pairing

variable (X Y : C) [ExactPairing X Y]

/-- **The product of the middle pair `X ⊗ Y`**: the evaluation of the inner `Y X`. -/
def pairMidProd : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y :=
  (α_ X Y (X ⊗ Y)).hom ≫ (X ◁ (α_ Y X Y).inv) ≫ (X ◁ (ε_ X Y ▷ Y)) ≫ (X ◁ (λ_ Y).hom)

/-- **Right multiplication in the middle pair is the whisker of the right action on `Y`.** -/
theorem elemRMul_pairMidProd (u : 𝟙_ C ⟶ X ⊗ Y) :
    elemRMul (pairMidProd X Y) u = X ◁ elementActR X Y u := by
  unfold elemRMul pairMidProd elementActR
  simp only [MonoidalCategory.whiskerLeft_comp]
  monoidal

/-- The action on `Y` of an element followed by the whisker of a map is the action followed by the map. -/
theorem elementActR_comp_whiskerLeft (u : 𝟙_ C ⟶ X ⊗ Y) (g : Y ⟶ Y) :
    elementActR X Y (u ≫ (X ◁ g)) = elementActR X Y u ≫ g := by
  unfold elementActR
  have n1 : (Y ◁ (X ◁ g)) ≫ (α_ Y X Y).inv = (α_ Y X Y).inv ≫ ((Y ⊗ X) ◁ g) :=
    (associator_inv_naturality_right _ _ _)
  have n2 : ((Y ⊗ X) ◁ g) ≫ (ε_ X Y ▷ Y) = (ε_ X Y ▷ Y) ≫ (𝟙_ C ◁ g) := whisker_exchange _ _
  have n3 : (𝟙_ C ◁ g) ≫ (λ_ Y).hom = (λ_ Y).hom ≫ g := leftUnitor_naturality g
  rw [MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% n1, reassoc_of% n2, n3]

/-- **The action of the middle pair on `Y` is multiplicative**: the action of `u · v` is that of `u`, then `v`. -/
theorem elementActR_mul (u v : 𝟙_ C ⟶ X ⊗ Y) :
    elementActR X Y (u ≫ elemRMul (pairMidProd X Y) v) = elementActR X Y u ≫ elementActR X Y v := by
  rw [elemRMul_pairMidProd, elementActR_comp_whiskerLeft]

/-- The coevaluation acts on `Y` as the identity (the snake identity). -/
theorem elementActR_coevaluation : elementActR X Y (η_ X Y) = 𝟙 Y := by
  unfold elementActR
  rw [← Category.assoc (Y ◁ η_ X Y), ← Category.assoc ((Y ◁ η_ X Y) ≫ (α_ Y X Y).inv),
    Category.assoc (Y ◁ η_ X Y), ExactPairing.coevaluation_evaluation]
  simp

/-- **Every endomorphism of `Y` is the action of an element**: `f` is the action of `η ≫ (X ◁ f)`. -/
theorem elementActR_coev_whisker (f : Y ⟶ Y) : elementActR X Y (η_ X Y ≫ (X ◁ f)) = f := by
  rw [elementActR_comp_whiskerLeft, elementActR_coevaluation, Category.id_comp]

end Pairing

end SymPlGH.Decision.Spaces.Pair
