module

public import SymPlGH.Evaluation.Odd.Chains.PositionCommute
public import SymPlGH.Evaluation.Odd.Detectors.LiftSelfMate
public import SymPlGH.Tensor.Symmetry.Twist
public import SymPlGH.Tensor.Symmetry.Changed

/-!
# The Frobenius laws of a position cut, read in the corner (Lemma 15.16)

See Lemma 15.16 and its proof (the `p`-corner of `F(c^S)` is a passage of `P_p := p calA` through `E_p`;
the pair map of the two letters of the probe, the cut of a carrier map of `D_L ⊗ D_L`).

Let `k : E → Z` be an isometry onto the range of a position `p` on a Frobenius algebra `Z` commuting with `p`, and let
the cut `E` carry the compressed product `m_E = (k ⊗ k) m k^*` and unit `η_E = η k^*` (`positionSplit`). For a map `g`
of `Z ⊗ Z`, its cut `ĝ = (k ⊗ k) g (k^* ⊗ k^*)` satisfies the three laws of `g` in the corner:

* `positionCut_unit`: if `g` fixes `η ⊗ η`, then `ĝ` fixes `η_E ⊗ η_E`;
* `positionCut_sandwich`: the sandwich `(1 ⊗ m_E)(ĝ ⊗ 1)(1 ⊗ m_E^*)` is the cut of the sandwich of `g`;
* `positionCut_selfMate`: if `g` is its own mate under the nested Frobenius cups of `Z`, then `ĝ` is its own mate
  under the nested Frobenius cups of `E`.

The position acts as the identity on `E` (`positionCut_unitLeft`) and commutes with every map, so it is absorbed by
the cut on both sides (`positionCut_absorb`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The nested cup is natural in the outer duality. -/
theorem nestCup_comp_outer {X₁ Y₁ X₂ Y₂ X₁' Y₁' : C} (η₁ : 𝟙_ C ⟶ X₁ ⊗ Y₁) (η₂ : 𝟙_ C ⟶ X₂ ⊗ Y₂)
    (f : X₁ ⟶ X₁') (g : Y₁ ⟶ Y₁') :
    nestCup (η₁ ≫ (f ⊗ₘ g)) η₂ = nestCup η₁ η₂ ≫ ((f ▷ X₂) ⊗ₘ (Y₂ ◁ g)) := by
  have e1 : g ≫ (λ_ Y₁').inv ≫ (η₂ ▷ Y₁') = (λ_ Y₁).inv ≫ (η₂ ▷ Y₁) ≫ ((X₂ ⊗ Y₂) ◁ g) := by
    rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange]
  have e2 : (f ⊗ₘ g) ≫ (X₁' ◁ ((λ_ Y₁').inv ≫ (η₂ ▷ Y₁'))) =
      (X₁ ◁ ((λ_ Y₁).inv ≫ (η₂ ▷ Y₁) ≫ ((X₂ ⊗ Y₂) ◁ g))) ≫ (f ▷ ((X₂ ⊗ Y₂) ⊗ Y₁')) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc, e1]
  unfold nestCup
  simp only [Category.assoc]
  rw [reassoc_of% e2, MonoidalCategory.tensorHom_def' (f ▷ X₂) (Y₂ ◁ g)]
  simp only [whiskerLeft_comp, Category.assoc]
  monoidal

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- A scalar on a tensor square, cut by an isometry on both letters, is the same scalar. -/
theorem positionCut_smul_id {E Z : C} (k : E ⟶ Z) (kiso : k ≫ d.adjoint k = 𝟙 E) (c : ℂ) :
    (k ⊗ₘ k) ≫ (c • 𝟙 (Z ⊗ Z)) ≫ (d.adjoint k ⊗ₘ d.adjoint k) = c • 𝟙 (E ⊗ E) := by
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, MonoidalCategory.tensorHom_comp_tensorHom, kiso,
    MonoidalCategory.id_tensorHom_id]

/-- An endomorphism of the unit fixing the target is absorbed by every map. -/
theorem unitLeft_absorb (p : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) (hY : unitLeft p Y = 𝟙 Y) :
    unitLeft p X ≫ f = f := by
  rw [unitLeft_natural, hY, Category.comp_id]

section PositionCut

variable (Z : FrobeniusAlgebra d) (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitCommutes p Z.obj) {E : C}
  (k : E ⟶ Z.obj) (kiso : k ≫ d.adjoint k = 𝟙 E) (krange : d.adjoint k ≫ k = unitLeft p Z.obj)
  (mD : E ⊗ E ⟶ E) (hmD : mD = (k ▷ E) ≫ (Z.obj ◁ k) ≫ Z.mul ≫ d.adjoint k)
  (uD : 𝟙_ C ⟶ E) (huD : uD = Z.unit ≫ d.adjoint k)

include kiso krange in
/-- **The position acts as the identity on its range.** -/
theorem positionCut_unitLeft : unitLeft p E = 𝟙 E := by
  calc unitLeft p E = unitLeft p E ≫ k ≫ d.adjoint k := by rw [kiso, Category.comp_id]
    _ = k ≫ (d.adjoint k ≫ k) ≫ d.adjoint k := by
        rw [← Category.assoc, unitLeft_natural, ← krange, Category.assoc]
    _ = 𝟙 E := by rw [Category.assoc, kiso, Category.comp_id, kiso]

include kiso krange in
/-- The position acts as the identity on `E ⊗ Y`. -/
theorem positionCut_unitLeft_tensor (Y : C) : unitLeft p (E ⊗ Y) = 𝟙 (E ⊗ Y) := by
  rw [← unitLeft_whiskerRight, positionCut_unitLeft Z p k kiso krange, id_whiskerRight]

include kiso krange in
/-- The inclusion `k` is fixed by the position. -/
theorem positionCut_k_unitLeft : k ≫ unitLeft p Z.obj = k := by
  rw [← krange, ← Category.assoc, kiso, Category.id_comp]

include kiso krange in
/-- The adjoint inclusion absorbs the position. -/
theorem positionCut_unitLeft_adj : unitLeft p Z.obj ≫ d.adjoint k = d.adjoint k := by
  rw [← krange, Category.assoc, kiso, Category.comp_id]

include hp in
/-- Whiskering a left action by `Z` is the left action on `Z ⊗ Y`. -/
theorem whiskerLeft_unitLeft_eq (Y : C) : Z.obj ◁ unitLeft p Y = unitLeft p (Z.obj ⊗ Y) := by
  rw [whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hp, unitLeft_whiskerRight]

include hmD in
/-- The adjoint of the cut multiplication is `k`, then the comultiplication of `Z`, then the
    adjoints of `k` on both factors. -/
theorem positionCut_adj_mul :
    d.adjoint mD = k ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint k) ≫ (d.adjoint k ▷ E) := by
  subst hmD
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint, Category.assoc]

include kiso krange hmD in
/-- The cut comultiplication followed by `k` on the first factor is `k`, then the comultiplication
    of `Z`, then the adjoint of `k` on the second factor. -/
theorem positionCut_comul_k : d.adjoint mD ≫ (k ▷ E) = k ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint k) := by
  rw [positionCut_adj_mul Z k mD hmD]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, krange, whisker_exchange, unitLeft_whiskerRight, ← Category.assoc (d.adjoint Z.mul),
    ← unitLeft_natural, Category.assoc, ← Category.assoc k, positionCut_k_unitLeft Z p k kiso krange]

include kiso krange hmD in
/-- **The coproduct of the cut, read in the corner.** -/
theorem positionCut_comul :
    (E ◁ d.adjoint mD) ≫ (α_ E E E).inv ≫ ((k ⊗ₘ k) ▷ E) =
      (k ⊗ₘ k) ≫ (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ ((Z.obj ⊗ Z.obj) ◁ d.adjoint k) := by
  have h := positionCut_comul_k Z p k kiso krange mD hmD
  calc (E ◁ d.adjoint mD) ≫ (α_ E E E).inv ≫ ((k ⊗ₘ k) ▷ E)
      = (E ◁ (d.adjoint mD ≫ (k ▷ E))) ≫ (α_ E Z.obj E).inv ≫ ((k ▷ Z.obj) ▷ E) := by
        rw [MonoidalCategory.tensorHom_def' k k]
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
        monoidal
    _ = (E ◁ (k ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint k))) ≫ (α_ E Z.obj E).inv ≫ ((k ▷ Z.obj) ▷ E) := by
        rw [h]
    _ = (k ▷ E) ≫ (Z.obj ◁ (k ≫ d.adjoint Z.mul ≫ (Z.obj ◁ d.adjoint k))) ≫ (α_ Z.obj Z.obj E).inv := by
        rw [← associator_inv_naturality_left, ← Category.assoc, whisker_exchange, Category.assoc]
    _ = (k ⊗ₘ k) ≫ (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ ((Z.obj ⊗ Z.obj) ◁ d.adjoint k) := by
        rw [MonoidalCategory.tensorHom_def k k]
        simp only [whiskerLeft_comp, Category.assoc]
        monoidal

include kiso krange hmD in
/-- **The product of the cut, read in the corner** (the adjoint of `positionCut_comul`). -/
theorem positionCut_mul :
    ((d.adjoint k ⊗ₘ d.adjoint k) ▷ E) ≫ (α_ E E E).hom ≫ (E ◁ mD) =
      ((Z.obj ⊗ Z.obj) ◁ k) ≫ (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
  have h := congrArg d.adjoint (positionCut_comul Z p k kiso krange mD hmD)
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_adjoint,
    SymPlGH.Tensor.Symmetry.MonoidalDagger.adjoint_associator_inv, SymPlGH.Tensor.Symmetry.adjoint_tensorHom d,
    Category.assoc] at h
  exact h

include hp kiso krange in
/-- The position on the third factor may be dropped before the cut triple product. -/
theorem positionCut_whiskerLeft_mul :
    ((Z.obj ⊗ Z.obj) ◁ unitLeft p Z.obj) ≫ (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫
        (d.adjoint k ⊗ₘ d.adjoint k) =
      (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_unitLeft_eq Z p hp,
    unitLeft_natural, MonoidalCategory.tensorHom_def', ← whiskerLeft_comp_assoc]
  simp only [Category.assoc]
  rw [positionCut_unitLeft_adj Z p k kiso krange]
  simp only [whiskerLeft_comp, Category.assoc]

include hp kiso krange hmD in
/-- **The sandwich of a cut pair map by the product of the cut is the cut of its sandwich.** -/
theorem positionCut_sandwich (g : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj) :
    (E ◁ d.adjoint mD) ≫ (α_ E E E).inv ≫ (((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) ▷ E) ≫
        (α_ E E E).hom ≫ (E ◁ mD) =
      (k ⊗ₘ k) ≫ ((Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ (g ▷ Z.obj) ≫
        (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul)) ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
  have h1 := positionCut_comul Z p k kiso krange mD hmD
  have h2 := positionCut_mul Z p k kiso krange mD hmD
  calc (E ◁ d.adjoint mD) ≫ (α_ E E E).inv ≫ (((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) ▷ E) ≫
        (α_ E E E).hom ≫ (E ◁ mD)
      = ((E ◁ d.adjoint mD) ≫ (α_ E E E).inv ≫ ((k ⊗ₘ k) ▷ E)) ≫ (g ▷ E) ≫
          (((d.adjoint k ⊗ₘ d.adjoint k) ▷ E) ≫ (α_ E E E).hom ≫ (E ◁ mD)) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = ((k ⊗ₘ k) ≫ (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ ((Z.obj ⊗ Z.obj) ◁ d.adjoint k)) ≫
          (g ▷ E) ≫ (((Z.obj ⊗ Z.obj) ◁ k) ≫ (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫
          (d.adjoint k ⊗ₘ d.adjoint k)) := by
        rw [h1, h2]
    _ = (k ⊗ₘ k) ≫ (Z.obj ◁ d.adjoint Z.mul) ≫ (α_ Z.obj Z.obj Z.obj).inv ≫ (g ▷ Z.obj) ≫
          ((Z.obj ⊗ Z.obj) ◁ unitLeft p Z.obj) ≫ (α_ Z.obj Z.obj Z.obj).hom ≫ (Z.obj ◁ Z.mul) ≫
          (d.adjoint k ⊗ₘ d.adjoint k) := by
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, krange]
    _ = _ := by
        rw [positionCut_whiskerLeft_mul Z p hp k kiso krange]
        simp only [Category.assoc]

include hp kiso krange in
/-- **The cut absorbs the position on both letters.** -/
theorem positionCut_absorb (g : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj) :
    (d.adjoint k ⊗ₘ d.adjoint k) ≫ ((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) =
      g ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
  have hE := positionCut_unitLeft_tensor Z p k kiso krange E
  rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, krange, MonoidalCategory.tensorHom_def,
    unitLeft_whiskerRight, whiskerLeft_unitLeft_eq Z p hp, Category.assoc, unitLeft_absorb p _ hE,
    unitLeft_absorb p _ hE]

include hp kiso krange huD in
/-- **A pair map fixing the tensor of the units cuts to one fixing the tensor of the units of the cut.** -/
theorem positionCut_unit (g : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj) (hg : (Z.unit ⊗ₘ Z.unit) ≫ g = Z.unit ⊗ₘ Z.unit) :
    (uD ⊗ₘ uD) ≫ ((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) = uD ⊗ₘ uD := by
  subst huD
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, positionCut_absorb Z p hp k kiso krange,
    ← Category.assoc, hg]

include kiso krange hmD huD in
/-- The Frobenius cup of the cut is the cut of the Frobenius cup. -/
theorem positionCut_cup : uD ≫ d.adjoint mD = (Z.unit ≫ d.adjoint Z.mul) ≫ (d.adjoint k ⊗ₘ d.adjoint k) := by
  rw [huD, positionCut_adj_mul Z k mD hmD, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← Category.assoc (d.adjoint k), krange, unitLeft_absorb p _ (positionCut_unitLeft_tensor Z p k kiso krange E)]

include hp kiso krange hmD huD in
/-- **The cut of a self-mate pair map is a self-mate pair map** for the nested Frobenius cups. -/
theorem positionCut_selfMate (g : Z.obj ⊗ Z.obj ⟶ Z.obj ⊗ Z.obj)
    (hg : nestCup (Z.unit ≫ d.adjoint Z.mul) (Z.unit ≫ d.adjoint Z.mul) ≫ (g ▷ (Z.obj ⊗ Z.obj)) =
      nestCup (Z.unit ≫ d.adjoint Z.mul) (Z.unit ≫ d.adjoint Z.mul) ≫ ((Z.obj ⊗ Z.obj) ◁ g)) :
    nestCup (uD ≫ d.adjoint mD) (uD ≫ d.adjoint mD) ≫ (((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) ▷ (E ⊗ E)) =
      nestCup (uD ≫ d.adjoint mD) (uD ≫ d.adjoint mD) ≫
        ((E ⊗ E) ◁ ((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k))) := by
  have hn : nestCup (uD ≫ d.adjoint mD) (uD ≫ d.adjoint mD) =
      nestCup (Z.unit ≫ d.adjoint Z.mul) (Z.unit ≫ d.adjoint Z.mul) ≫
        ((d.adjoint k ⊗ₘ d.adjoint k) ⊗ₘ (d.adjoint k ⊗ₘ d.adjoint k)) := by
    rw [positionCut_cup Z p k kiso krange mD hmD uD huD, nestCup_comp_outer, nestCup_comp, Category.assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, ← MonoidalCategory.tensorHom_def,
      ← MonoidalCategory.tensorHom_def']
  have ha := positionCut_absorb Z p hp k kiso krange g
  have e1 : ((d.adjoint k ⊗ₘ d.adjoint k) ⊗ₘ (d.adjoint k ⊗ₘ d.adjoint k)) ≫
      (((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k)) ▷ (E ⊗ E)) =
      (g ▷ (Z.obj ⊗ Z.obj)) ≫ ((d.adjoint k ⊗ₘ d.adjoint k) ⊗ₘ (d.adjoint k ⊗ₘ d.adjoint k)) := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, ha, Category.comp_id,
      ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have e2 : ((d.adjoint k ⊗ₘ d.adjoint k) ⊗ₘ (d.adjoint k ⊗ₘ d.adjoint k)) ≫
      ((E ⊗ E) ◁ ((k ⊗ₘ k) ≫ g ≫ (d.adjoint k ⊗ₘ d.adjoint k))) =
      ((Z.obj ⊗ Z.obj) ◁ g) ≫ ((d.adjoint k ⊗ₘ d.adjoint k) ⊗ₘ (d.adjoint k ⊗ₘ d.adjoint k)) := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, ha, Category.comp_id,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [hn, Category.assoc, Category.assoc, e1, e2, ← Category.assoc, ← Category.assoc, hg]

end PositionCut

end SymPlGH.Evaluation.Odd.Chains
