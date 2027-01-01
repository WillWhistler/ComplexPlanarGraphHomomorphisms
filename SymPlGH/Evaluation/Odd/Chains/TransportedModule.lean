module

public import SymPlGH.Evaluation.Odd.Chains.MoritaDescent

/-!
# The action transported across a passage (Section 15)

Section 15.

For a special dagger Frobenius algebra `E`, an object `D` and a passage `c : E ⊗ D → D ⊗ E` of `E`
through `D` (the inverse of the host passage of the probe through `E`) natural for the product, the
unit and the coproduct of `E`, every dagger module `N` over `E` gives the dagger module `D ⊗ N` with
the action `(1_D ⊗ act_N)(c ⊗ 1_N)` (`DaggerModule.transport`).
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

/-- Naturality of the passage of `E` through `D` for the coproduct of `E`. -/
def ComulNatural {D : C} (E : FrobeniusAlgebra d) (c : Passage d E.obj D) : Prop :=
  c.map ≫ (D ◁ d.adjoint E.mul) =
    (d.adjoint E.mul ▷ D) ≫ (α_ E.obj E.obj D).hom ≫ (E.obj ◁ c.map) ≫ (α_ E.obj D E.obj).inv ≫
      (c.map ▷ E.obj) ≫ (α_ D E.obj E.obj).hom

namespace DaggerModule

variable {E : FrobeniusAlgebra d} {D : C} (c : Passage d E.obj D) (N : DaggerModule E)

/-- The transported action `(1_D ⊗ act_N)(c ⊗ 1_N)`. -/
def transportAct : E.obj ⊗ (D ⊗ N.obj) ⟶ D ⊗ N.obj :=
  (α_ E.obj D N.obj).inv ≫ (c.map ▷ N.obj) ≫ (α_ D E.obj N.obj).hom ≫ (D ◁ N.act)

/-- The action transported across a unit-respecting passage is unital. -/
theorem transport_unit (hunit : c.UnitFlip E) :
    (λ_ (D ⊗ N.obj)).inv ≫ (E.unit ▷ (D ⊗ N.obj)) ≫ transportAct c N = 𝟙 (D ⊗ N.obj) := by
  have h1 : (λ_ (D ⊗ N.obj)).inv ≫ (E.unit ▷ (D ⊗ N.obj)) ≫ transportAct c N =
      (((λ_ D).inv ≫ (E.unit ▷ D) ≫ c.map) ▷ N.obj) ≫ (α_ D E.obj N.obj).hom ≫ (D ◁ N.act) := by
    unfold transportAct; monoidal
  have h2 : (((ρ_ D).inv ≫ (D ◁ E.unit)) ▷ N.obj) ≫ (α_ D E.obj N.obj).hom ≫ (D ◁ N.act) =
      D ◁ ((λ_ N.obj).inv ≫ (E.unit ▷ N.obj) ≫ N.act) := by
    monoidal
  rw [h1, hunit, h2, N.act_unit, MonoidalCategory.whiskerLeft_id]

/-- Interchange of the passage with a map on the acted-on object. -/
theorem transport_exchange {X Y : C} (f : X ⟶ Y) :
    (E.obj ◁ (D ◁ f)) ≫ (α_ E.obj D Y).inv ≫ (c.map ▷ Y) =
      (α_ E.obj D X).inv ≫ (c.map ▷ X) ≫ ((D ⊗ E.obj) ◁ f) := by
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
    MonoidalCategory.whisker_exchange]

/-- The action transported across a multiplication-natural passage is associative. -/
theorem transport_assoc (hmul : c.MulNatural E) :
    (E.mul ▷ (D ⊗ N.obj)) ≫ transportAct c N =
      (α_ E.obj E.obj (D ⊗ N.obj)).hom ≫ (E.obj ◁ transportAct c N) ≫ transportAct c N := by
  have h1 : (E.mul ▷ (D ⊗ N.obj)) ≫ transportAct c N =
      (α_ (E.obj ⊗ E.obj) D N.obj).inv ≫ (((E.mul ▷ D) ≫ c.map) ▷ N.obj) ≫
        (α_ D E.obj N.obj).hom ≫ (D ◁ N.act) := by
    unfold transportAct; monoidal
  have step : ((D ◁ E.mul) ▷ N.obj) ≫ (α_ D E.obj N.obj).hom ≫ (D ◁ N.act) =
      (α_ D (E.obj ⊗ E.obj) N.obj).hom ≫ (D ◁ (α_ E.obj E.obj N.obj).hom) ≫
        (D ◁ (E.obj ◁ N.act)) ≫ (D ◁ N.act) := by
    rw [MonoidalCategory.associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
      N.act_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp]
  rw [h1, hmul]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [step]
  unfold transportAct
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  first | rw [reassoc_of% (transport_exchange c N.act)] | (dsimp only; rw [reassoc_of% (transport_exchange c N.act)])
  monoidal

/-- Interchange of a two-letter map with a whiskered map on the third letter. -/
theorem whisker_exchange_three {A B A' B' X Y : C} (g : A ⊗ B ⟶ A' ⊗ B') (f : X ⟶ Y) :
    (A ◁ (B ◁ f)) ≫ (α_ A B Y).inv ≫ (g ▷ Y) = (α_ A B X).inv ≫ (g ▷ X) ≫ ((A' ⊗ B') ◁ f) := by
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
    MonoidalCategory.whisker_exchange]

/-- The coproduct of the unit of `E` passes `D` (from the unit flip and the coproduct naturality). -/
theorem copUnit_pass (hunit : c.UnitFlip E) (hcomul : ComulNatural E c) :
    (λ_ D).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ D) ≫ (α_ E.obj E.obj D).hom ≫ (E.obj ◁ c.map) =
      (ρ_ D).inv ≫ (D ◁ (E.unit ≫ d.adjoint E.mul)) ≫ (α_ D E.obj E.obj).inv ≫
        (d.adjoint c.map ▷ E.obj) ≫ (α_ E.obj D E.obj).hom := by
  have pass : (λ_ D).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ D) ≫ (α_ E.obj E.obj D).hom ≫
      (E.obj ◁ c.map) ≫ (α_ E.obj D E.obj).inv ≫ (c.map ▷ E.obj) ≫ (α_ D E.obj E.obj).hom =
      (ρ_ D).inv ≫ (D ◁ (E.unit ≫ d.adjoint E.mul)) := by
    have hc := hcomul
    unfold ComulNatural at hc
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, ← hc, ← Category.assoc,
      ← Category.assoc, Category.assoc (λ_ D).inv, hunit, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  have cancel : ((α_ E.obj D E.obj).inv ≫ (c.map ▷ E.obj) ≫ (α_ D E.obj E.obj).hom) ≫
      ((α_ D E.obj E.obj).inv ≫ (d.adjoint c.map ▷ E.obj) ≫ (α_ E.obj D E.obj).hom) =
      𝟙 (E.obj ⊗ (D ⊗ E.obj)) := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
      c.unitary_left, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  calc (λ_ D).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ D) ≫ (α_ E.obj E.obj D).hom ≫ (E.obj ◁ c.map)
      = ((λ_ D).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ D) ≫ (α_ E.obj E.obj D).hom ≫ (E.obj ◁ c.map)) ≫
          ((α_ E.obj D E.obj).inv ≫ (c.map ▷ E.obj) ≫ (α_ D E.obj E.obj).hom) ≫
          ((α_ D E.obj E.obj).inv ≫ (d.adjoint c.map ▷ E.obj) ≫ (α_ E.obj D E.obj).hom) := by
        simp only [Category.assoc] at cancel ⊢
        rw [cancel, Category.comp_id]
    _ = _ := by
        simp only [Category.assoc] at pass ⊢
        rw [reassoc_of% pass]

/-- **The transported action is a dagger action** (Section 15, by the dagger squares). -/
theorem transport_adjoint (hunit : c.UnitFlip E) (hcomul : ComulNatural E c) :
    d.adjoint (transportAct c N) =
      (λ_ (D ⊗ N.obj)).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ (D ⊗ N.obj)) ≫
        (α_ E.obj E.obj (D ⊗ N.obj)).hom ≫ (E.obj ◁ transportAct c N) := by
  have R1 : (λ_ (D ⊗ N.obj)).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ (D ⊗ N.obj)) ≫
        (α_ E.obj E.obj (D ⊗ N.obj)).hom ≫ (E.obj ◁ transportAct c N) =
      (((λ_ D).inv ≫ ((E.unit ≫ d.adjoint E.mul) ▷ D) ≫ (α_ E.obj E.obj D).hom ≫
          (E.obj ◁ c.map)) ▷ N.obj) ≫ (α_ E.obj (D ⊗ E.obj) N.obj).hom ≫
        (E.obj ◁ (α_ D E.obj N.obj).hom) ≫ (E.obj ◁ (D ◁ N.act)) := by
    unfold transportAct; monoidal
  rw [R1, copUnit_pass c hunit hcomul]
  unfold transportAct
  simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    adjoint_associator_inv, Category.assoc]
  rw [N.act_adjoint]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (whisker_exchange_three (d.adjoint c.map) N.act)]
  monoidal

/-- **The transported dagger module** `D ⊗ N` (for Lemma 21.5). -/
def transport (hmul : c.MulNatural E) (hunit : c.UnitFlip E) (hcomul : ComulNatural E c) :
    DaggerModule E where
  obj := D ⊗ N.obj
  act := transportAct c N
  act_assoc := transport_assoc c N hmul
  act_unit := transport_unit c N hunit
  act_adjoint := transport_adjoint c N hunit hcomul

end DaggerModule

end SymPlGH.Evaluation.Odd.Chains
