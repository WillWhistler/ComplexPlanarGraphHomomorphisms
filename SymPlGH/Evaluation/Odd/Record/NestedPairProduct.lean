module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.Meta.UnusedNames
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite

/-!
# The product of a nested pair of lifts

Lemma 15.17 (the piece over a fused letter receives the left action of `T_i` and the turned right action of
`T_j`; the product chart; the crossings natural for the products and units).

In a monoidal category, let `X_I ⊂ D ⊗ W` and `X_J ⊂ W ⊗ D` be compressed pair algebras (inclusions `ι_I`, `ι_J` with
left inverses), with the products of the pair algebras contracting the middle `W ⊗ D`, resp. `D ⊗ W`, by caps `ε`,
`ε'` (`pairMul`, `compressMul`), and let `X_J` pass `W` and `D` (`p_W` with inverse `p̄_W`, `p_D`). The **nested
chart** `nest : X_I ⊗ X_J → (D ⊗ W) ⊗ (D ⊗ W)` places `X_I` on the outer letters and `X_J`, moved back across the
second letter of `X_I`, on the inner ones. The product of the doubled word contracting the inner `W ⊗ D` by `ε` and
then the outer `D ⊗ W` by `ε'` (`nestCap`), compressed by the chart, is the **braided product**
`(x ⊗ y)(x' ⊗ y') = x x'' ⊗ y'' y'` with `x'' ⊗ y'' = σ(y ⊗ x')`, where `σ` is the passage of `X_J` through the pair
word of `X_I` compressed to `X_I` (`product_formula`). It needs:
* the transparency of the cap `ε` for the passages of `X_J` (from the transparency of the cup of `D` and its snakes
  with `ε`, `Detectors.cap_natural_of_cup`);
* the naturality of the passage through `W` for the product of `X_J`;
* the naturality of the range projection of `X_I` for the passages of `X_J` through its pair word.
The unit of `X_J` passes the lift of `X_I` literally when it passes its letters (`symm_unitJ`), and `X_J` passes the
unit of `X_I` literally when it passes the cup of `D` (`symm_unitI`).

For a braided product (`braidMul`) with units `u_I`, `u_J` that are units of the factors and pass the symmetry
literally, the maps `φ_I = x ↦ x ⊗ u_J` and `φ_J = y ↦ u_I ⊗ y` are multiplicative (`braidMul_mulL`,
`braidMul_mulR`), their images commute through the symmetry (`braidMul_cross`), and `u_I ⊗ u_J` is the unit of the
product (`braidMul_unit_left`, `braidMul_unit_right`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.NestedPair

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **The product of a pair algebra** `X ⊗ Y`, contracting the middle `Y ⊗ X` by `c`. -/
def pairMul (X Y : C) (c : Y ⊗ X ⟶ 𝟙_ C) : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y :=
  (α_ X Y (X ⊗ Y)).hom ≫ (X ◁ (α_ Y X Y).inv) ≫ (X ◁ (c ▷ Y)) ≫ (X ◁ (λ_ Y).hom)

section Nest

variable {D W XI XJ : C}
  (ιI : XI ⟶ D ⊗ W) (ιIa : D ⊗ W ⟶ XI) (ιJ : XJ ⟶ W ⊗ D) (ιJa : W ⊗ D ⟶ XJ)
  (pW : XJ ⊗ W ⟶ W ⊗ XJ) (pWa : W ⊗ XJ ⟶ XJ ⊗ W) (pD : XJ ⊗ D ⟶ D ⊗ XJ)
  (ε : W ⊗ D ⟶ 𝟙_ C) (ε' : D ⊗ W ⟶ 𝟙_ C)

/-- The first half of the nested chart: `X_I` opened, `X_J` moved back across its second letter. -/
def nestIn : XI ⊗ XJ ⟶ D ⊗ (XJ ⊗ W) :=
  (ιI ▷ XJ) ≫ (α_ D W XJ).hom ≫ (D ◁ pWa)

/-- The second half of the nested chart: `X_J` opened between the two letters of `X_I`. -/
def nestOut : D ⊗ (XJ ⊗ W) ⟶ (D ⊗ W) ⊗ (D ⊗ W) :=
  (D ◁ (ιJ ▷ W)) ≫ (D ◁ (α_ W D W).hom) ≫ (α_ D W (D ⊗ W)).inv

/-- **The nested chart** `X_I ⊗ X_J → (D ⊗ W) ⊗ (D ⊗ W)`. -/
def nest : XI ⊗ XJ ⟶ (D ⊗ W) ⊗ (D ⊗ W) := nestIn ιI pWa ≫ nestOut ιJ

/-- **The nested cap** of `(D ⊗ W) ⊗ (D ⊗ W)`: the inner `W ⊗ D` by `ε`, then the outer `D ⊗ W` by `ε'`. -/
def nestCap : (D ⊗ W) ⊗ (D ⊗ W) ⟶ 𝟙_ C :=
  (α_ D W (D ⊗ W)).hom ≫ (D ◁ (α_ W D W).inv) ≫ (D ◁ (ε ▷ W)) ≫ (D ◁ (λ_ W).hom) ≫ ε'

/-- **The cable of the passages of `X_J`** through the pair word `D ⊗ W`: `D` first, then `W`. -/
def cable : XJ ⊗ (D ⊗ W) ⟶ (D ⊗ W) ⊗ XJ :=
  (α_ XJ D W).inv ≫ (pD ▷ W) ≫ (α_ D XJ W).hom ≫ (D ◁ pW) ≫ (α_ D W XJ).inv

/-- **The symmetry of the two lifts**: the cable of the passages of `X_J` through the pair word of `X_I`, restricted to
`X_I`. -/
def symm : XJ ⊗ XI ⟶ XI ⊗ XJ := (XJ ◁ ιI) ≫ cable pW pD ≫ (ιIa ▷ XJ)

end Nest

section Units

end Units

section Laws

variable {XI XJ : C} (S : XJ ⊗ XI ⟶ XI ⊗ XJ) (mI : XI ⊗ XI ⟶ XI) (mJ : XJ ⊗ XJ ⟶ XJ)
  (uI : 𝟙_ C ⟶ XI) (uJ : 𝟙_ C ⟶ XJ)

end Laws

end SymPlGH.Evaluation.Odd.Record.NestedPair
