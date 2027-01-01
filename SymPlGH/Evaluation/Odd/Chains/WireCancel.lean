module

public import SymPlGH.Evaluation.Odd.Chains.WireModule

/-!
# Cancellation of the cut wire (Section 15)

Section 15.

With the normalisation `d d^* = 1` of the evaluation (`EndAlgebra.EvNorm`, Section 15: the constant
rank `m` gives `d d^* = 1_A`), the map `cancel F = (d ⊗ 1)(1 ⊗ F)(d^* ⊗ 1)` inverts `f ↦ 1_M ⊗ f`
(`cancel_whiskerLeft`), so `f ↦ 1_M ⊗ f` is injective (`whiskerLeft_injective`), and every map
commuting with the action of `E = M Mᵛ` on the wire is of this form (`eq_whiskerLeft_cancel`).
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

/-- The normalisation `d d^* = 1` of the evaluation (Section 15). -/
def EvNorm : Prop := d.adjoint A.ev ≫ A.ev = 𝟙 (𝟙_ C)

/-- **Cancellation of `M` on the left** (Section 15): `cancel F = (d ⊗ 1)(1 ⊗ F)(d^* ⊗ 1)`. -/
def cancel {X Y : C} (F : A.M ⊗ X ⟶ A.M ⊗ Y) : X ⟶ Y :=
  (λ_ X).inv ≫ (d.adjoint A.ev ▷ X) ≫ (α_ A.Md A.M X).hom ≫ (A.Md ◁ F) ≫ (α_ A.Md A.M Y).inv ≫
    (A.ev ▷ Y) ≫ (λ_ Y).hom

/-- For a normalized evaluation, cancelling `M ◁ f` returns `f`. -/
theorem cancel_whiskerLeft (h : A.EvNorm) {X Y : C} (f : X ⟶ Y) : A.cancel (A.M ◁ f) = f := by
  have e : A.cancel (A.M ◁ f) = (λ_ X).inv ≫ ((d.adjoint A.ev ≫ A.ev) ▷ X) ≫ (λ_ X).hom ≫ f := by
    unfold cancel
    rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc]
    monoidal
  rw [e, show d.adjoint A.ev ≫ A.ev = 𝟙 (𝟙_ C) from h]
  simp

/-- For a normalized evaluation, left whiskering by `M` is injective. -/
theorem whiskerLeft_injective (h : A.EvNorm) {X Y : C} {f g : X ⟶ Y} (e : A.M ◁ f = A.M ◁ g) :
    f = g := by
  rw [← A.cancel_whiskerLeft h f, ← A.cancel_whiskerLeft h g, e]

/-- `F` commutes with the action of `E = M Mᵛ` on the wire factor. -/
def ELinear {X Y : C} (F : A.M ⊗ X ⟶ A.M ⊗ Y) : Prop :=
  (α_ (A.M ⊗ A.Md) A.M X).inv ≫ (A.wireAct ▷ X) ≫ F =
    ((A.M ⊗ A.Md) ◁ F) ≫ (α_ (A.M ⊗ A.Md) A.M Y).inv ≫ (A.wireAct ▷ Y)

/-- **`E`-linear maps are `1_M ⊗ f`** (Section 15, the equivalence by `M`): insert `d^*` next to the
wire, act by `E` and use `d d^* = 1`. -/
theorem eq_whiskerLeft_cancel (h : A.EvNorm) {X Y : C} (F : A.M ⊗ X ⟶ A.M ⊗ Y) (lin : A.ELinear F) :
    F = A.M ◁ A.cancel F := by
  have ins : 𝟙 (A.M ⊗ X) = ((A.M ◁ (λ_ X).inv) ≫ (A.M ◁ (d.adjoint A.ev ▷ X)) ≫
      (A.M ◁ (α_ A.Md A.M X).hom) ≫ (α_ A.M A.Md (A.M ⊗ X)).inv) ≫
      (α_ (A.M ⊗ A.Md) A.M X).inv ≫ (A.wireAct ▷ X) := by
    have e : ((A.M ◁ (λ_ X).inv) ≫ (A.M ◁ (d.adjoint A.ev ▷ X)) ≫
        (A.M ◁ (α_ A.Md A.M X).hom) ≫ (α_ A.M A.Md (A.M ⊗ X)).inv) ≫
        (α_ (A.M ⊗ A.Md) A.M X).inv ≫ (A.wireAct ▷ X) =
        A.M ◁ ((λ_ X).inv ≫ ((d.adjoint A.ev ≫ A.ev) ▷ X) ≫ (λ_ X).hom) := by
      unfold wireAct; monoidal
    rw [e, show d.adjoint A.ev ≫ A.ev = 𝟙 (𝟙_ C) from h]
    simp
  calc F = 𝟙 (A.M ⊗ X) ≫ F := (Category.id_comp F).symm
    _ = ((A.M ◁ (λ_ X).inv) ≫ (A.M ◁ (d.adjoint A.ev ▷ X)) ≫
          (A.M ◁ (α_ A.Md A.M X).hom) ≫ (α_ A.M A.Md (A.M ⊗ X)).inv) ≫
          ((A.M ⊗ A.Md) ◁ F) ≫ (α_ (A.M ⊗ A.Md) A.M Y).inv ≫ (A.wireAct ▷ Y) := by
        rw [← lin]; conv_lhs => rw [ins]
        simp only [Category.assoc]
    _ = A.M ◁ A.cancel F := by
        unfold cancel wireAct; monoidal

variable {A}

/-- The descent action is `E`-linear: acting on the wire and then descending is descending and then
acting. -/
theorem descentAction_linear {hl : A.Laws} (Y : DaggerModule (A.toFrobenius hl)) :
    ((A.M ⊗ A.Md) ◁ descentAction Y) ≫ Y.act =
      (α_ (A.M ⊗ A.Md) A.M (A.Md ⊗ Y.obj)).inv ≫ (A.wireAct ▷ (A.Md ⊗ Y.obj)) ≫ descentAction Y := by
  have h := Y.act_assoc
  have h' : ((A.M ⊗ A.Md) ◁ Y.act) ≫ Y.act =
      (α_ (A.M ⊗ A.Md) (A.M ⊗ A.Md) Y.obj).inv ≫ (A.mul ▷ Y.obj) ≫ Y.act := by
    rw [show (A.toFrobenius hl).mul = A.mul from rfl] at h
    rw [h]; simp
  unfold descentAction
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h']
  unfold mul wireAct; monoidal

/-- **The Morita factor is `E`-linear** (Section 15): with `χ` unitary, `χ` intertwines the
transported action on `D M` with the action on the wire of `M P`. -/
theorem chi_linear {hl : A.Laws} (Y : DaggerModule (A.toFrobenius hl)) {X : C} (ι : X ⟶ A.Md ⊗ Y.obj)
    (chi : Y.obj ⟶ A.M ⊗ X) (hchi : d.adjoint chi = (A.M ◁ ι) ≫ descentAction Y)
    (unit : d.adjoint chi ≫ chi = 𝟙 (A.M ⊗ X)) (counit : chi ≫ d.adjoint chi = 𝟙 Y.obj) :
    Y.act ≫ chi = ((A.M ⊗ A.Md) ◁ chi) ≫ (α_ (A.M ⊗ A.Md) A.M X).inv ≫ (A.wireAct ▷ X) := by
  have adjLin : ((A.M ⊗ A.Md) ◁ d.adjoint chi) ≫ Y.act =
      (α_ (A.M ⊗ A.Md) A.M X).inv ≫ (A.wireAct ▷ X) ≫ d.adjoint chi := by
    rw [hchi, MonoidalCategory.whiskerLeft_comp, Category.assoc, descentAction_linear,
      ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.associator_inv_naturality_right_assoc]
  calc Y.act ≫ chi = ((A.M ⊗ A.Md) ◁ (chi ≫ d.adjoint chi)) ≫ Y.act ≫ chi := by
        rw [counit, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ((A.M ⊗ A.Md) ◁ chi) ≫ (((A.M ⊗ A.Md) ◁ d.adjoint chi) ≫ Y.act) ≫ chi := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by rw [adjLin]; simp only [Category.assoc, unit, Category.comp_id]

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
