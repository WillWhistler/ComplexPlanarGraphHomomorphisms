module

public import SymPlGH.Evaluation.Odd.Structure.Opened
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The Morita descent of a probe (Lemma 15.16)

Lemma 15.16 and its proof (the left action `b_0` of `E_p` on `D M`, the balanced product
`P := Mᵛ ⊗_(E_p) (D M)`, and the map `χ := b_0^* : D M → M P`, a unitary Morita factor: the product, unit and
dagger squares make `b_0 b_0^* = 1` and `b_0^* b_0` the balancing projection, inserting the coproduct of the
unit between the two actions, so `X = Mᵛ ⊗_(E_z) D M`, `χ = b_0^*` give the unitary factor).

On the opened category of `Structure/Opened.lean`:

* `DaggerModule E`: a left module `(Y, b)` over a special dagger Frobenius algebra `E` whose action is
  a dagger action, `b^* = (1 ⊗ b)(m^* η ⊗ 1)` (the adjoint inserts the coproduct of the unit).
* `DaggerModule.act_coisometry`: `b b^* = 1` (specialness and the unit law).
* `DaggerModule.act_projection`: `b^* b` is the balancing projection of `E ⊗_E Y` (`regBalancing`),
  from the coproduct of the unit read on both sides (`copUnit_left`, `copUnit_right`, the Frobenius
  law).
* `moritaFactor_unitary`: if `b : M ⊗ Z → Y` has `b b^* = 1` and `b^* b = 1_M ⊗ Π` for a projection
  `Π` on `Z` split by an isometry `ι : X → Z`, then `χ = (1_M ⊗ ι^*) b^* : Y → M ⊗ X` is unitary.
* `EndAlgebra`: `E = M Mᵛ` with the product contracting `Mᵛ M` by `d`; `EndAlgebra.balancing`: the
  balancing projection of `Mᵛ ⊗_E Y`; `regBalancing_eq`: the balancing of `E ⊗_E Y` is `1_M` tensor
  it; `EndAlgebra.moritaDescent`: for every dagger module `Y` over `E` and a splitting
  `X = Mᵛ ⊗_E Y`, the factor `χ : Y → M ⊗ X` is unitary (Lemma 15.16).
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

/-- **The Morita factor is unitary** (Lemma 15.16): with `b b^* = 1`, `b^* b = 1_M ⊗ Π` and `Π` split by
the isometry `ι`, the factor `χ = (1_M ⊗ ι^*) ∘ b^*` is unitary. In composition order `b^*` is
`d.adjoint b`. -/
theorem moritaFactor_unitary {M Z Y X : C} (b : M ⊗ Z ⟶ Y) (proj₀ : Z ⟶ Z) (ι : X ⟶ Z)
    (coiso : d.adjoint b ≫ b = 𝟙 Y) (proj : b ≫ d.adjoint b = M ◁ proj₀)
    (iso : ι ≫ d.adjoint ι = 𝟙 X) (range : d.adjoint ι ≫ ι = proj₀) :
    (d.adjoint b ≫ (M ◁ d.adjoint ι)) ≫ (M ◁ ι) ≫ b = 𝟙 Y ∧
      ((M ◁ ι) ≫ b) ≫ d.adjoint b ≫ (M ◁ d.adjoint ι) = 𝟙 (M ⊗ X) := by
  constructor
  · calc (d.adjoint b ≫ (M ◁ d.adjoint ι)) ≫ (M ◁ ι) ≫ b
        = d.adjoint b ≫ (M ◁ (d.adjoint ι ≫ ι)) ≫ b := by
          simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc]
      _ = d.adjoint b ≫ (b ≫ d.adjoint b) ≫ b := by rw [range, proj]
      _ = (d.adjoint b ≫ b) ≫ (d.adjoint b ≫ b) := by simp only [Category.assoc]
      _ = 𝟙 Y := by rw [coiso, Category.id_comp]
  · calc ((M ◁ ι) ≫ b) ≫ d.adjoint b ≫ (M ◁ d.adjoint ι)
        = (M ◁ ι) ≫ (b ≫ d.adjoint b) ≫ (M ◁ d.adjoint ι) := by simp only [Category.assoc]
      _ = M ◁ (ι ≫ (d.adjoint ι ≫ ι) ≫ d.adjoint ι) := by
          rw [proj, range]; simp only [MonoidalCategory.whiskerLeft_comp]
      _ = 𝟙 (M ⊗ X) := by
          rw [Category.assoc, reassoc_of% iso, iso, MonoidalCategory.whiskerLeft_id]

/-- The adjoint of the inverse associator is the associator. -/
theorem adjoint_associator_inv (X Y Z : C) : d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The adjoint form of the Frobenius law: `(m^* ⊗ 1)` then `(1 ⊗ m)` is `m^* m`. -/
theorem frobenius_adj (E : FrobeniusAlgebra d) :
    (d.adjoint E.mul ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom ≫ (E.obj ◁ E.mul) =
      E.mul ≫ d.adjoint E.mul := by
  have h := congrArg d.adjoint E.frobenius
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, adjoint_associator_inv,
    d.adjoint_adjoint, Category.assoc] at h
  exact h

/-- **The coproduct of the unit, multiplied on the right, is the coproduct**:
`(1 ⊗ m)(m^* η ⊗ 1) = m^*`. -/
theorem copUnit_left (E : FrobeniusAlgebra d) :
    (λ_ E.obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ E.obj) ≫ (α_ E.obj E.obj E.obj).hom ≫
      (E.obj ◁ E.mul) = d.adjoint E.mul := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, frobenius_adj E]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (λ_ E.obj).inv, E.unit_mul,
    Category.id_comp]

/-- **The coproduct of the unit, multiplied on the left, is the coproduct**:
`(m ⊗ 1)(1 ⊗ m^* η) = m^*`. -/
theorem copUnit_right (E : FrobeniusAlgebra d) :
    (ρ_ E.obj).inv ≫ (E.obj ◁ (E.unit ≫ d.adjoint E.mul)) ≫ (α_ E.obj E.obj E.obj).inv ≫
      (E.mul ▷ E.obj) = d.adjoint E.mul := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, E.frobenius]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (ρ_ E.obj).inv, E.mul_unit,
    Category.id_comp]

/-- **A dagger module** over a special dagger Frobenius algebra (Lemma 15.16): an associative unital
left action whose adjoint inserts the coproduct of the unit. -/
structure DaggerModule (E : FrobeniusAlgebra d) where
  obj : C
  act : E.obj ⊗ obj ⟶ obj
  act_assoc : (E.mul ▷ obj) ≫ act = (α_ E.obj E.obj obj).hom ≫ (E.obj ◁ act) ≫ act
  act_unit : (λ_ obj).inv ≫ (E.unit ▷ obj) ≫ act = 𝟙 obj
  act_adjoint : d.adjoint act =
    (λ_ obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ obj) ≫ (α_ E.obj E.obj obj).hom ≫ (E.obj ◁ act)

namespace DaggerModule

variable {E : FrobeniusAlgebra d} (Y : DaggerModule E)

/-- **`b b^* = 1`** for a dagger action (specialness and the unit law). -/
theorem act_coisometry : d.adjoint Y.act ≫ Y.act = 𝟙 Y.obj := by
  rw [Y.act_adjoint]
  simp only [Category.assoc]
  calc (λ_ Y.obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj) ≫ (α_ E.obj E.obj Y.obj).hom ≫
        (E.obj ◁ Y.act) ≫ Y.act
      = (λ_ Y.obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj) ≫ (E.mul ▷ Y.obj) ≫ Y.act := by
        rw [Y.act_assoc]
    _ = (λ_ Y.obj).inv ≫ ((E.unit ≫ (d.adjoint E.mul ≫ E.mul)) ▷ Y.obj) ≫ Y.act := by
        simp only [Category.assoc, MonoidalCategory.comp_whiskerRight]
    _ = 𝟙 Y.obj := by rw [E.special, Category.comp_id, Y.act_unit]

/-- The balancing projection of `E ⊗_E Y` (the regular right action of `E` on itself and the left
action on `Y`, joined by the coproduct of the unit). -/
def regBalancing : E.obj ⊗ Y.obj ⟶ E.obj ⊗ Y.obj :=
  (E.obj ◁ (λ_ Y.obj).inv) ≫ (E.obj ◁ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj)) ≫
    (E.obj ◁ (α_ E.obj E.obj Y.obj).hom) ≫ (α_ E.obj E.obj (E.obj ⊗ Y.obj)).inv ≫
      (E.mul ▷ (E.obj ⊗ Y.obj)) ≫ (E.obj ◁ Y.act)

/-- The coproduct of the unit acts on the left of `E ⊗ Y` as the comultiplication. -/
theorem left_cop :
    (λ_ (E.obj ⊗ Y.obj)).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ (E.obj ⊗ Y.obj)) ≫
      (α_ E.obj E.obj (E.obj ⊗ Y.obj)).hom ≫ (E.obj ◁ (α_ E.obj E.obj Y.obj).inv) ≫
        (E.obj ◁ (E.mul ▷ Y.obj)) = (d.adjoint E.mul ▷ Y.obj) ≫ (α_ E.obj E.obj Y.obj).hom := by
  conv_rhs => rw [← copUnit_left E]
  monoidal

/-- The coproduct of the unit acts in the middle of `E ⊗ Y` as the comultiplication. -/
theorem right_cop :
    (E.obj ◁ (λ_ Y.obj).inv) ≫ (E.obj ◁ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj)) ≫
      (E.obj ◁ (α_ E.obj E.obj Y.obj).hom) ≫ (α_ E.obj E.obj (E.obj ⊗ Y.obj)).inv ≫
        (E.mul ▷ (E.obj ⊗ Y.obj)) = (d.adjoint E.mul ▷ Y.obj) ≫ (α_ E.obj E.obj Y.obj).hom := by
  conv_rhs => rw [← copUnit_right E]
  monoidal

/-- **`b^* b` is the balancing projection** (Lemma 15.16). -/
theorem act_projection : Y.act ≫ d.adjoint Y.act = Y.regBalancing := by
  rw [Y.act_adjoint]
  have key : (E.obj ◁ (E.mul ▷ Y.obj)) ≫ (E.obj ◁ Y.act) =
      (E.obj ◁ (α_ E.obj E.obj Y.obj).hom) ≫ (E.obj ◁ (E.obj ◁ Y.act)) ≫ (E.obj ◁ Y.act) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Y.act_assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  calc Y.act ≫ (λ_ Y.obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj) ≫
        (α_ E.obj E.obj Y.obj).hom ≫ (E.obj ◁ Y.act)
      = ((λ_ (E.obj ⊗ Y.obj)).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ (E.obj ⊗ Y.obj)) ≫
          (α_ E.obj E.obj (E.obj ⊗ Y.obj)).hom ≫ (E.obj ◁ (α_ E.obj E.obj Y.obj).inv)) ≫
          (E.obj ◁ (E.mul ▷ Y.obj)) ≫ (E.obj ◁ Y.act) := by
        rw [key]
        have n1 : Y.act ≫ (λ_ Y.obj).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ Y.obj) =
            (λ_ (E.obj ⊗ Y.obj)).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ (E.obj ⊗ Y.obj)) ≫
              ((E.obj ⊗ E.obj) ◁ Y.act) := by
          rw [← Category.assoc, MonoidalCategory.leftUnitor_inv_naturality, Category.assoc,
            MonoidalCategory.whisker_exchange]
        have n2 : ((E.obj ⊗ E.obj) ◁ Y.act) ≫ (α_ E.obj E.obj Y.obj).hom =
            (α_ E.obj E.obj (E.obj ⊗ Y.obj)).hom ≫ (E.obj ◁ (E.obj ◁ Y.act)) := by
          rw [MonoidalCategory.associator_naturality_right]
        simp only [Category.assoc]
        rw [reassoc_of% n1, reassoc_of% n2]
        rw [MonoidalCategory.whiskerLeft_inv_hom_assoc]
    _ = ((d.adjoint E.mul ▷ Y.obj) ≫ (α_ E.obj E.obj Y.obj).hom) ≫ (E.obj ◁ Y.act) := by
        rw [← Y.left_cop]; simp only [Category.assoc]
    _ = Y.regBalancing := by
        rw [← Y.right_cop]; simp only [regBalancing, Category.assoc]

end DaggerModule

/-- **The endomorphism algebra of a cut wire** (Lemma 15.16): `E = M Mᵛ` with
the product contracting the adjacent `Mᵛ M` by the normalised evaluation `d` and the unit `u`; the
laws are those of a special dagger Frobenius algebra, the special normalization of the cut endomorphism algebras
(Lemma 15.16). -/
structure EndAlgebra (d : MonoidalDagger C) where
  M : C
  Md : C
  ev : Md ⊗ M ⟶ 𝟙_ C
  unit : 𝟙_ C ⟶ M ⊗ Md

namespace EndAlgebra

variable (A : EndAlgebra d)

/-- The product `1_M ⊗ d ⊗ 1_(Mᵛ)` of `E = M Mᵛ`. -/
def mul : (A.M ⊗ A.Md) ⊗ (A.M ⊗ A.Md) ⟶ A.M ⊗ A.Md :=
  (α_ A.M A.Md (A.M ⊗ A.Md)).hom ≫ (A.M ◁ (α_ A.Md A.M A.Md).inv) ≫ (A.M ◁ (A.ev ▷ A.Md)) ≫
    (A.M ◁ (λ_ A.Md).hom)

/-- The laws of a special dagger Frobenius algebra for the product and unit of `E`. -/
structure Laws : Prop where
  mul_assoc : (A.mul ▷ (A.M ⊗ A.Md)) ≫ A.mul =
    (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).hom ≫ ((A.M ⊗ A.Md) ◁ A.mul) ≫ A.mul
  unit_mul : (λ_ (A.M ⊗ A.Md)).inv ≫ (A.unit ▷ (A.M ⊗ A.Md)) ≫ A.mul = 𝟙 (A.M ⊗ A.Md)
  mul_unit : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ A.unit) ≫ A.mul = 𝟙 (A.M ⊗ A.Md)
  special : d.adjoint A.mul ≫ A.mul = 𝟙 (A.M ⊗ A.Md)
  frobenius : ((A.M ⊗ A.Md) ◁ d.adjoint A.mul) ≫ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) (A.M ⊗ A.Md)).inv ≫
    (A.mul ▷ (A.M ⊗ A.Md)) = A.mul ≫ d.adjoint A.mul

/-- `E` as a special dagger Frobenius algebra. -/
abbrev toFrobenius (h : A.Laws) : FrobeniusAlgebra d where
  obj := A.M ⊗ A.Md
  mul := A.mul
  unit := A.unit
  mul_assoc := h.mul_assoc
  unit_mul := h.unit_mul
  mul_unit := h.mul_unit
  special := h.special
  frobenius := h.frobenius

variable {A} {h : A.Laws}

/-- **The balancing projection of `Mᵛ ⊗_E Y`** (Lemma 15.16): insert the coproduct of the unit of
`E`, contract `Mᵛ M` by `d` on the left and act on `Y` on the right. -/
def balancing (Y : DaggerModule (A.toFrobenius h)) : A.Md ⊗ Y.obj ⟶ A.Md ⊗ Y.obj :=
  (A.Md ◁ (λ_ Y.obj).inv) ≫ (A.Md ◁ ((A.unit ≫ d.adjoint A.mul) ▷ Y.obj)) ≫
    (A.Md ◁ (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y.obj).hom) ≫
    (A.Md ◁ (α_ A.M A.Md ((A.M ⊗ A.Md) ⊗ Y.obj)).hom) ≫
    (α_ A.Md A.M (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).inv ≫
    (A.ev ▷ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))) ≫ (λ_ (A.Md ⊗ ((A.M ⊗ A.Md) ⊗ Y.obj))).hom ≫
    (A.Md ◁ Y.act)

/-- The regular balancing of a dagger module is the balancing of `Y` whiskered by `M`, conjugated
    by associators. -/
theorem regBalancing_eq (Y : DaggerModule (A.toFrobenius h)) :
    Y.regBalancing = (α_ A.M A.Md Y.obj).hom ≫ (A.M ◁ balancing Y) ≫ (α_ A.M A.Md Y.obj).inv := by
  simp only [DaggerModule.regBalancing, balancing, toFrobenius, mul]
  monoidal

/-- The action `b : M ⊗ (Mᵛ ⊗ Y) → Y` of `E = M Mᵛ` on `Y`, reassociated. -/
def descentAction (Y : DaggerModule (A.toFrobenius h)) : A.M ⊗ (A.Md ⊗ Y.obj) ⟶ Y.obj :=
  (α_ A.M A.Md Y.obj).inv ≫ Y.act

/-- **The Morita descent** (Lemma 15.16): for a dagger module `Y` over `E = M Mᵛ` and a
splitting `ι : X → Mᵛ ⊗ Y` of the balancing projection (`X = Mᵛ ⊗_E Y`), the factor
`χ = (1_M ⊗ ι^*) (α^{-1} b)^* : Y → M ⊗ X` is unitary. -/
theorem moritaDescent (Y : DaggerModule (A.toFrobenius h)) {X : C} (ι : X ⟶ A.Md ⊗ Y.obj)
    (iso : ι ≫ d.adjoint ι = 𝟙 X) (range : d.adjoint ι ≫ ι = balancing Y) :
    (d.adjoint (descentAction Y) ≫ (A.M ◁ d.adjoint ι)) ≫ (A.M ◁ ι) ≫ descentAction Y = 𝟙 Y.obj ∧
      ((A.M ◁ ι) ≫ descentAction Y) ≫ d.adjoint (descentAction Y) ≫ (A.M ◁ d.adjoint ι) =
        𝟙 (A.M ⊗ X) := by
  refine moritaFactor_unitary (descentAction Y) (balancing Y) ι ?_ ?_ iso range
  all_goals unfold descentAction
  · rw [d.adjoint_comp, adjoint_associator_inv, Category.assoc, Iso.hom_inv_id_assoc]
    exact Y.act_coisometry
  · rw [d.adjoint_comp, adjoint_associator_inv, Category.assoc, ← Category.assoc Y.act,
      Y.act_projection, regBalancing_eq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
