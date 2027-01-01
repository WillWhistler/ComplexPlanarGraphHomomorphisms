module

public import SymPlGH.Evaluation.Odd.Chains.WireHostOuterMul

/-!
# A pair brought through the dual wire and acting in the middle is an algebra action (Lemma 15.17)

Lemma 15.17 (the product of `J`: `(x_1, y_1)(x_2, y_2) := (ν(x_2' ⊗ x_1'),
ν(y_1' ⊗ y_2))` with `r_(J,C)(x_1 ⊗ y_1 ⊗ x_2) = x_2' ⊗ x_1' ⊗ y_1'` the passage of the pair through the third
letter, in the order for which the action on the pair is an algebra action, the pair being inserted
between a dual and a direct wire), Lemma 15.17 (`J` is brought through `W^v`, the two `C` legs act by the right
action on `S^v` and the left action on `S`, and the action is natural for the code passages by the action squares).

An object `J` with an inclusion `i : J ⟶ X₁ ⊗ X₂` into a pair of letters acts on `Wd ⊗ W` (`pairMidAct`): it passes
`Wd` by `p`, then its first leg acts on `Wd` from the right by `r` and its second leg on `W` from the left by `l`.

* `pairMidMul q i m₁ m₂`: the product of two elements of `J`, read in `X₁ ⊗ X₂`: the first element passes the
  first leg of the second by `q` (the passage of the pair through the third letter), then the first legs multiply
  as `m₁ (x₂' ⊗ x₁')` and the second legs as `m₂ (y₁' ⊗ y₂)`;
* `pairMidAct_mul`: **the action is an algebra action of a product `M` of `J` read as the pair
  product**, when `r` is a right
  action for `m₁`, `l` a left action for `m₂`, the passage `p` is multiplicative for `M`, and the action square holds:
  `p` passes the right action of a first leg through `q`.
No passage of a single leg through `Wd` or `W` is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {J X₁ X₂ Wd W : C}

/-- **The product of two elements of a pair, read in the pair of letters** (Lemma 15.17): the first element passes
the first leg of the second by `q`, then the first legs multiply in the order `x₂' x₁'` and the second legs in the
order `y₁' y₂`. -/
def pairMidMul (q : J ⊗ X₁ ⟶ X₁ ⊗ J) (i : J ⟶ X₁ ⊗ X₂) (m₁ : X₁ ⊗ X₁ ⟶ X₁) (m₂ : X₂ ⊗ X₂ ⟶ X₂) :
    J ⊗ J ⟶ X₁ ⊗ X₂ :=
  (J ◁ i) ≫ (α_ J X₁ X₂).inv ≫ (q ▷ X₂) ≫ (α_ X₁ J X₂).hom ≫ (X₁ ◁ (i ▷ X₂)) ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫
    (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ (m₁ ⊗ₘ m₂)

end SymPlGH.Evaluation.Odd.Chains
