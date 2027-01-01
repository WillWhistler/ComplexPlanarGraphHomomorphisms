module

public import SymPlGH.Evaluation.Odd.Chains.WireCancel

/-!
# The Frobenius structure of the descended probe (Lemma 15.16)

Lemma 15.16 and its proof (`P` carries the special dagger Frobenius structure transported from `D` along `χ`,
and cancellation on the left by `M` has explicit inverse on maps of the form `1_M f`).

* `DaggerModule.transport_map`: `1_D ⊗ g` intertwines the transported actions when `g` intertwines.
* `FrobeniusProbe`: a probe `D` that is a special dagger Frobenius algebra, with the inverse host
  passage `c` of `E` through `D`, natural for the products and units of `E` and of `D`.
* `FrobeniusProbe.mulD_linear`: the product of `D`, tensored with `M`, intertwines the twice
  transported action on `D (D M)` with the transported action on `D M`.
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

/-- Interchange of a map on a two-letter prefix with a whiskered map on the remaining letter. -/
theorem whisker_exchange_pair {A B Z X Y : C} (g : A ⊗ B ⟶ Z) (f : X ⟶ Y) :
    (A ◁ (B ◁ f)) ≫ (α_ A B Y).inv ≫ (g ▷ Y) = (α_ A B X).inv ≫ (g ▷ X) ≫ (Z ◁ f) := by
  rw [← Category.assoc, MonoidalCategory.associator_inv_naturality_right, Category.assoc,
    MonoidalCategory.whisker_exchange]

namespace DaggerModule

variable {E : FrobeniusAlgebra d} {D : C} (c : Passage d E.obj D)

/-- `1_D ⊗ g` intertwines the transported actions when `g` intertwines the actions. -/
theorem transport_map (N N' : DaggerModule E) (g : N.obj ⟶ N'.obj)
    (hg : N.act ≫ g = (E.obj ◁ g) ≫ N'.act) :
    transportAct c N ≫ (D ◁ g) = (E.obj ◁ (D ◁ g)) ≫ transportAct c N' := by
  unfold transportAct
  rw [reassoc_of% (whisker_exchange_three c.map g)]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hg]
  rw [MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.associator_naturality_right_assoc]

end DaggerModule

namespace EndAlgebra

variable {A : EndAlgebra d}

/-- **A probe with a Frobenius structure and its host passage** (Lemma 15.16): the inverse host
passage `c : E ⊗ D → D ⊗ E` is natural for the product, unit and coproduct of `E` and for the product
and unit of `D`, and `ι` splits the balancing projection of `Mᵛ ⊗_E (D M)`. -/
structure FrobeniusProbe (hl : A.Laws) (hs : A.Snake) where
  DF : FrobeniusAlgebra d
  c : Passage d (A.M ⊗ A.Md) DF.obj
  c_mul : c.MulNatural (A.toFrobenius hl)
  c_unit : c.UnitFlip (A.toFrobenius hl)
  c_comul : ComulNatural (A.toFrobenius hl) c
  c_Dmul : ((A.M ⊗ A.Md) ◁ DF.mul) ≫ c.map =
    (α_ (A.M ⊗ A.Md) DF.obj DF.obj).inv ≫ (c.map ▷ DF.obj) ≫ (α_ DF.obj (A.M ⊗ A.Md) DF.obj).hom ≫
      (DF.obj ◁ c.map) ≫ (α_ DF.obj DF.obj (A.M ⊗ A.Md)).inv ≫ (DF.mul ▷ (A.M ⊗ A.Md))
  c_Dunit : (ρ_ (A.M ⊗ A.Md)).inv ≫ ((A.M ⊗ A.Md) ◁ DF.unit) ≫ c.map =
    (λ_ (A.M ⊗ A.Md)).inv ≫ (DF.unit ▷ (A.M ⊗ A.Md))
  P : C
  ι : P ⟶ A.Md ⊗ (DF.obj ⊗ A.M)
  iso : ι ≫ d.adjoint ι = 𝟙 P
  range : d.adjoint ι ≫ ι = balancing ((A.wireModule hl hs).transport c c_mul c_unit c_comul)

namespace FrobeniusProbe

variable {hl : A.Laws} {hs : A.Snake} (X : A.FrobeniusProbe hl hs)

/-- The dagger module `D M`. -/
abbrev T1 : DaggerModule (A.toFrobenius hl) :=
  (A.wireModule hl hs).transport X.c X.c_mul X.c_unit X.c_comul

/-- The dagger module `D (D M)`. -/
abbrev T2 : DaggerModule (A.toFrobenius hl) := X.T1.transport X.c X.c_mul X.c_unit X.c_comul

/-- **The product of `D` tensored with `M` is `E`-linear** (from the product naturality of `c`). -/
theorem mulD_linear :
    X.T2.act ≫ ((α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M)) =
      ((A.M ⊗ A.Md) ◁ ((α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M))) ≫ X.T1.act := by
  have r1 : ((A.M ⊗ A.Md) ◁ ((α_ X.DF.obj X.DF.obj A.M).inv ≫ (X.DF.mul ▷ A.M))) ≫ X.T1.act =
      ((A.M ⊗ A.Md) ◁ (α_ X.DF.obj X.DF.obj A.M).inv) ≫
        (α_ (A.M ⊗ A.Md) (X.DF.obj ⊗ X.DF.obj) A.M).inv ≫
        ((((A.M ⊗ A.Md) ◁ X.DF.mul) ≫ X.c.map) ▷ A.M) ≫ (α_ X.DF.obj (A.M ⊗ A.Md) A.M).hom ≫
        (X.DF.obj ◁ A.wireAct) := by
    simp only [T1, DaggerModule.transport, DaggerModule.transportAct, wireModule]
    monoidal
  rw [r1, X.c_Dmul]
  simp only [T2, T1, DaggerModule.transport, DaggerModule.transportAct, wireModule,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whisker_exchange_pair X.DF.mul A.wireAct]
  monoidal

end FrobeniusProbe

end EndAlgebra

end SymPlGH.Evaluation.Odd.Chains
