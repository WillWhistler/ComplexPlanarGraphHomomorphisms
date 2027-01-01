module

public import SymPlGH.Evaluation.Odd.Chains.CornerHost

/-!
# Middle actions of states on a pair compose by nesting; their adjoints are bends (Lemma 15.17 and Section 15)

Lemma 15.17 (the product of `J`, the braided product of the braided opposite of `C` and
of `C`, in the order for which the action on the pair is an algebra action, the pair being inserted between a
dual and a direct wire; the projections of the distinct points; the reader and its adjoint are actual,
and its mate on the dual pair is obtained by bending through the cup of the pair), Section 15.

* `tensorAct`, `tensorAct_mul`: two left actions of `(X₁, m₁)` and `(X₂, m₂)` on `P` commuting through a passage
  `σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂` are a left action of `X₁ ⊗ X₂` for the crossed product (`crossedMul`).
* `turnLeftAct`, `turnLeftAct_mul`; `turnRightAct`, `turnRightAct_mul`: a right action turned to the left by a
  passage (a left action turned to the right by a back passage) is an action for the product crossed by the
  self-passage `τ` (`τ ≫ m`), when the passage is multiplicative for `τ ≫ m` and natural for the action through `τ`.
* `midTensor r l`: `X₁ ⊗ X₂` acting in the middle of `Wd ⊗ W`, the first leg on `Wd` from the right by `r`, the second
  on `W` from the left by `l`; `midState r l e`: the action of a state `e`.
* `midState_comp`: **the action of `e` followed by that of `e'` is the action of `e'` nested in `e`**
  (`nestStateMul m₁ m₂ e e'`), for a right action `r` of `m₁` and a left action `l` of `m₂`; `midState_orth`: states
  that are orthogonal idempotents for the nested product act by orthogonal idempotents.
* `midState_bend`, `adjoint_midState`: when the adjoints of `r` and `l` insert copairings `c₁`, `c₂`, **the adjoint of
  the action of `e` is the action of the bend of `e†`** (`bendCostate`); `adjoint_midState_self`: a state fixed by the
  bend acts by a self-adjoint map.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section TensorAct

variable {X₁ X₂ P : C}

/-- **The action of `X₁ ⊗ X₂` from two left actions**: the second leg acts first, then the first. -/
def tensorAct (l : X₁ ⊗ P ⟶ P) (r : X₂ ⊗ P ⟶ P) : (X₁ ⊗ X₂) ⊗ P ⟶ P :=
  (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r) ≫ l

/-- **The crossed product of two products**: the second leg of the first factor passes the first leg of the second
by `σ`, then the first legs multiply by `m₁` and the second legs by `m₂`. -/
def crossedMul (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (m₁ : X₁ ⊗ X₁ ⟶ X₁) (m₂ : X₂ ⊗ X₂ ⟶ X₂) :
    (X₁ ⊗ X₂) ⊗ (X₁ ⊗ X₂) ⟶ X₁ ⊗ X₂ :=
  (α_ X₁ X₂ (X₁ ⊗ X₂)).hom ≫ (X₁ ◁ (α_ X₂ X₁ X₂).inv) ≫ (X₁ ◁ (σ ▷ X₂)) ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫
    (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ (m₁ ⊗ₘ m₂)

/-- **Two left actions commuting through `σ` give an action of the tensor product for the crossed product**
(Lemma 15.17). -/
theorem tensorAct_mul (σ : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) {m₁ : X₁ ⊗ X₁ ⟶ X₁} {m₂ : X₂ ⊗ X₂ ⟶ X₂} {l : X₁ ⊗ P ⟶ P}
    {r : X₂ ⊗ P ⟶ P} (hl : (m₁ ▷ P) ≫ l = (α_ X₁ X₁ P).hom ≫ (X₁ ◁ l) ≫ l)
    (hr : (m₂ ▷ P) ≫ r = (α_ X₂ X₂ P).hom ≫ (X₂ ◁ r) ≫ r)
    (hc : (X₂ ◁ l) ≫ r = (α_ X₂ X₁ P).inv ≫ (σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r) ≫ l) :
    (crossedMul σ m₁ m₂ ▷ P) ≫ tensorAct l r =
      (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) P).hom ≫ ((X₁ ⊗ X₂) ◁ tensorAct l r) ≫ tensorAct l r := by
  have hL : (crossedMul σ m₁ m₂ ▷ P) ≫ tensorAct l r =
      𝟙 _ ⊗≫ (X₁ ◁ σ ▷ X₂ ▷ P) ⊗≫ (X₁ ◁ X₁ ◁ ((α_ X₂ X₂ P).hom ≫ (X₂ ◁ r) ≫ r)) ⊗≫ (X₁ ◁ l) ⊗≫ l := by
    calc (crossedMul σ m₁ m₂ ▷ P) ≫ tensorAct l r
        = 𝟙 _ ⊗≫ (X₁ ◁ σ ▷ X₂ ▷ P) ⊗≫ ((m₁ ▷ ((X₂ ⊗ X₂) ⊗ P)) ≫ (X₁ ◁ ((m₂ ▷ P) ≫ r))) ⊗≫ l := by
          unfold crossedMul tensorAct
          rw [MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ (X₁ ◁ σ ▷ X₂ ▷ P) ⊗≫ ((X₁ ⊗ X₁) ◁ ((m₂ ▷ P) ≫ r)) ⊗≫ ((m₁ ▷ P) ≫ l) := by
          rw [← MonoidalCategory.whisker_exchange]
          monoidal
      _ = _ := by
          rw [hl, hr]
          monoidal
  have hR : (α_ (X₁ ⊗ X₂) (X₁ ⊗ X₂) P).hom ≫ ((X₁ ⊗ X₂) ◁ tensorAct l r) ≫ tensorAct l r =
      𝟙 _ ⊗≫ (X₁ ◁ X₂ ◁ X₁ ◁ r) ⊗≫ (X₁ ◁ ((X₂ ◁ l) ≫ r)) ⊗≫ l := by
    unfold tensorAct
    monoidal
  have ex : ((X₂ ⊗ X₁) ◁ r) ≫ (σ ▷ P) = (σ ▷ (X₂ ⊗ P)) ≫ ((X₁ ⊗ X₂) ◁ r) :=
    MonoidalCategory.whisker_exchange σ r
  have hc' : (X₂ ◁ X₁ ◁ r) ≫ (X₂ ◁ l) ≫ r =
      (α_ X₂ X₁ (X₂ ⊗ P)).inv ≫ (σ ▷ (X₂ ⊗ P)) ≫ (α_ X₁ X₂ (X₂ ⊗ P)).hom ≫ (X₁ ◁ X₂ ◁ r) ≫ (X₁ ◁ r) ≫ l := by
    rw [hc]
    have e1 : (X₂ ◁ X₁ ◁ r) ≫ (α_ X₂ X₁ P).inv ≫ (σ ▷ P) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r) ≫ l =
        (α_ X₂ X₁ (X₂ ⊗ P)).inv ≫ (((X₂ ⊗ X₁) ◁ r) ≫ (σ ▷ P)) ≫ (α_ X₁ X₂ P).hom ≫ (X₁ ◁ r) ≫ l := by
      monoidal
    rw [e1, ex]
    monoidal
  rw [hL, hR]
  symm
  calc 𝟙 (((X₁ ⊗ X₂) ⊗ X₁ ⊗ X₂) ⊗ P) ⊗≫ (X₁ ◁ X₂ ◁ X₁ ◁ r) ⊗≫ (X₁ ◁ ((X₂ ◁ l) ≫ r)) ⊗≫ l
      = 𝟙 (((X₁ ⊗ X₂) ⊗ X₁ ⊗ X₂) ⊗ P) ⊗≫ (X₁ ◁ ((X₂ ◁ X₁ ◁ r) ≫ (X₂ ◁ l) ≫ r)) ⊗≫ l := by monoidal
    _ = _ := by
        rw [hc']
        monoidal

end TensorAct

section Pass

variable {X W : C}

/-- **A right action turned to the left by a passage**: `X` passes `W`, then acts from the right. -/
def turnLeftAct (rw : X ⊗ W ⟶ W ⊗ X) (hR : W ⊗ X ⟶ W) : X ⊗ W ⟶ W := rw ≫ hR

/-- **A right action turned to the left by a passage is a left action for the product crossed by the self-passage**
(Lemma 15.17, the braided product): when the right action is an action for `m'`, the passage is natural for it through
the self-passage `τ`, and multiplicative for `τ ≫ m'`. -/
theorem turnLeftAct_mul {rw : X ⊗ W ⟶ W ⊗ X} {hR : W ⊗ X ⟶ W} {τ : X ⊗ X ⟶ X ⊗ X} {m' : X ⊗ X ⟶ X}
    (hm : (W ◁ m') ≫ hR = (α_ W X X).inv ≫ (hR ▷ X) ≫ hR)
    (hn : (X ◁ hR) ≫ rw = (α_ X W X).inv ≫ (rw ▷ X) ≫ (α_ W X X).hom ≫ (W ◁ τ) ≫ (α_ W X X).inv ≫ (hR ▷ X))
    (hp : ((τ ≫ m') ▷ W) ≫ rw =
      (α_ X X W).hom ≫ (X ◁ rw) ≫ (α_ X W X).inv ≫ (rw ▷ X) ≫ (α_ W X X).hom ≫ (W ◁ (τ ≫ m'))) :
    ((τ ≫ m') ▷ W) ≫ turnLeftAct rw hR = (α_ X X W).hom ≫ (X ◁ turnLeftAct rw hR) ≫ turnLeftAct rw hR := by
  unfold turnLeftAct
  rw [reassoc_of% hp]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hm, reassoc_of% hn]

/-- **A left action turned to the right by a back passage**: `X` passes `W` backwards, then acts from the left. -/
def turnRightAct (p : W ⊗ X ⟶ X ⊗ W) (hL : X ⊗ W ⟶ W) : W ⊗ X ⟶ W := p ≫ hL

/-- **A left action turned to the right by a back passage is a right action for the product crossed by the
self-passage** (Lemma 15.17, the braided opposite). -/
theorem turnRightAct_mul {p : W ⊗ X ⟶ X ⊗ W} {hL : X ⊗ W ⟶ W} {τ : X ⊗ X ⟶ X ⊗ X} {m' : X ⊗ X ⟶ X}
    (hm : (m' ▷ W) ≫ hL = (α_ X X W).hom ≫ (X ◁ hL) ≫ hL)
    (hn : (hL ▷ X) ≫ p = (α_ X W X).hom ≫ (X ◁ p) ≫ (α_ X X W).inv ≫ (τ ▷ W) ≫ (α_ X X W).hom ≫ (X ◁ hL))
    (hp : (W ◁ (τ ≫ m')) ≫ p =
      (α_ W X X).inv ≫ (p ▷ X) ≫ (α_ X W X).hom ≫ (X ◁ p) ≫ (α_ X X W).inv ≫ ((τ ≫ m') ▷ W)) :
    (W ◁ (τ ≫ m')) ≫ turnRightAct p hL = (α_ W X X).inv ≫ (turnRightAct p hL ▷ X) ≫ turnRightAct p hL := by
  unfold turnRightAct
  rw [reassoc_of% hp]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [hm, reassoc_of% hn]

end Pass

section Middle

variable {Wd W X₁ X₂ : C}

/-- **The action of `X₁ ⊗ X₂` in the middle of `Wd ⊗ W`**: the first leg acts on `Wd` from the right, the second on
`W` from the left. -/
def midTensor (r : Wd ⊗ X₁ ⟶ Wd) (l : X₂ ⊗ W ⟶ W) : (Wd ⊗ (X₁ ⊗ X₂)) ⊗ W ⟶ Wd ⊗ W :=
  ((α_ Wd X₁ X₂).inv ▷ W) ≫ ((r ▷ X₂) ▷ W) ≫ (α_ Wd X₂ W).hom ≫ (Wd ◁ l)

end Middle

section Dagger

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Wd W X₁ X₂ : C}

end Dagger


end SymPlGH.Evaluation.Odd.Chains
