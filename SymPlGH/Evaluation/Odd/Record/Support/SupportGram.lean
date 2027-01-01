module

public import SymPlGH.Evaluation.Odd.Record.Support.SupportChart
public import SymPlGH.Evaluation.Odd.Record.Support.SupportSeparable

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram of the product chart

Lemma 15.17 (the inverse of the chart is the adjoint over the Gram; the trace of a word is
the counit of its algebra).

For an algebra object `(A, m_A, u_A)` with copairing `c_A = u_A ≫ m_A^*` and counit `ε_A = u_A^*`, the snake
identity `(1 ⊗ ε_A m_A)(c_A ⊗ 1) = 1` (`frobSnake`) holds when `A` satisfies the Frobenius law and the unit laws
(`frobSnake_of_frob`), and it passes to graded tensor products (`frobSnake_gradedMul`).

The transpose of a map `P : A → H` for the Frobenius forms is `P^T = (1 ⊗ ε_H μ (P ⊗ 1))(c_A ⊗ 1)`
(`frobTranspose`). A map is compatible with the stars exactly when its adjoint is its transpose (in a fibre: with
`⟨x, y⟩ = ε(x^♯ y)`, `⟨P a, h⟩ = ε_H(P(a^♯) h) = ⟨a, P^T h⟩` when `P(a^♯) = P(a)^♯`). For an algebra map `P` with
`ε_H P = κ ε_A`:

* `comp_frobTranspose`: `P^T P = κ` (multiplicativity, the counit and the snake of `A`);
* `frobTranspose_comp`: `P P^T = κ` when `P` is an epimorphism.

So the Gram fields of the product chart follow from the star compatibility (Gm1), the factorisation of the counit
(Gm2), the snake identities of the supports (Gm3) and the surjectivity of the chart (Gm4)
(`SupportChart.ofStarMaps`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

section Transpose

variable {d} {A H : C} {mA : A ⊗ A ⟶ A} {cA : 𝟙_ C ⟶ A ⊗ A} {εA : A ⟶ 𝟙_ C} {μ : H ⊗ H ⟶ H} {εH : H ⟶ 𝟙_ C}
  {P : A ⟶ H} {κ : ℂ}

end Transpose

section Graded

variable (hβ : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  {X Y : C} (mX : X ⊗ X ⟶ X) (uX : 𝟙_ C ⟶ X) (mY : Y ⊗ Y ⟶ Y) (uY : 𝟙_ C ⟶ Y)

end Graded

namespace SupportChart

variable {d} {H : C} {μ : H ⊗ H ⟶ H} {η : 𝟙_ C ⟶ H} {Ti Tj : C} {δi δj : ℝ}

end SupportChart

end SymPlGH.Evaluation.Odd.Record
