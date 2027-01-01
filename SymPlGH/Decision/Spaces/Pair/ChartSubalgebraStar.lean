module

public import SymPlGH.Decision.Spaces.Pair.ChartMidStar

/-!
# The involution through a chart onto an adjoint-closed subalgebra (Lemma 15.17)

Section 15 (the block units of the vacuum act on `S` as orthogonal projections; the range is a unital
adjoint-closed graded algebra; opposite and right trace).

* `pairMidProd_frobenius`, `pairMidProd_unit_mul`, `pairMidProd_mul_unit`: the middle pair `X ⊗ Y` of an exact
  pairing is a dagger Frobenius algebra with unit the coevaluation, for any dagger;
  `frobRStar_pairMid`: **its Frobenius involution is the involution `midStar`**;
* `frobRStar_chart_of_range`: **a multiplicative chart `ψ : H → A` of Frobenius algebras with initial projection `E`
  and range projection `P₀` carries the involution**, `frobRStar (b ≫ ψ) = frobRStar b ≫ ψ`, when the coproduct of
  the unit of `A` is graded for `P₀` (`V ≫ N† ≫ (1 ⊗ P₀) = V ≫ N† ≫ (P₀ ⊗ P₀)`, so that the range is closed under the
  involution) and the image `p` of the unit of `H` fixes the range by left multiplication;
* `elementActR_star_of_vacuumChart`: into the middle pair, the image of a cut `U ≫ Q` of the unit of `H` by a
  self-adjoint projection commuting with the product obeys the `*`-law.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section Pairing

variable (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y]

/-- **The Frobenius law of the middle pair**, for any dagger. -/
theorem pairMidProd_frobenius :
    ((X ⊗ Y) ◁ d.adjoint (pairMidProd X Y)) ≫ (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).inv ≫ (pairMidProd X Y ▷ (X ⊗ Y)) =
      pairMidProd X Y ≫ d.adjoint (pairMidProd X Y) := by
  have ha : ∀ A B D : C, d.adjoint (α_ A B D).inv = (α_ A B D).hom := fun A B D => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have ex : ((Y ⊗ X) ◁ d.adjoint (ε_ X Y)) ≫ (ε_ X Y ▷ (Y ⊗ X)) =
      (ε_ X Y ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint (ε_ X Y)) :=
    MonoidalCategory.whisker_exchange (ε_ X Y) (d.adjoint (ε_ X Y))
  have l : ((X ⊗ Y) ◁ d.adjoint (pairMidProd X Y)) ≫ (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).inv ≫
      (pairMidProd X Y ▷ (X ⊗ Y)) =
      𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗≫ (X ◁ ((((Y ⊗ X) ◁ d.adjoint (ε_ X Y)) ≫ (ε_ X Y ▷ (Y ⊗ X))) ▷ Y)) ⊗≫
        𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
    unfold pairMidProd
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ha,
      d.adjoint_leftUnitor]
    monoidal
  have r : pairMidProd X Y ≫ d.adjoint (pairMidProd X Y) =
      𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗≫ (X ◁ (((ε_ X Y ▷ 𝟙_ C) ≫ (𝟙_ C ◁ d.adjoint (ε_ X Y))) ▷ Y)) ⊗≫
        𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
    unfold pairMidProd
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ha,
      d.adjoint_leftUnitor]
    monoidal
  rw [l, r, ex]

/-- **The coevaluation is a left unit of the middle pair** (the snake identity of `X`). -/
theorem pairMidProd_unit_mul : (λ_ (X ⊗ Y)).inv ≫ (η_ X Y ▷ (X ⊗ Y)) ≫ pairMidProd X Y = 𝟙 (X ⊗ Y) := by
  have e : (λ_ (X ⊗ Y)).inv ≫ (η_ X Y ▷ (X ⊗ Y)) ≫ pairMidProd X Y =
      ((λ_ X).inv ≫ (η_ X Y ▷ X) ≫ (α_ X Y X).hom ≫ (X ◁ ε_ X Y) ≫ (ρ_ X).hom) ▷ Y := by
    unfold pairMidProd; monoidal
  rw [e, ← Category.assoc (η_ X Y ▷ X), ← Category.assoc ((η_ X Y ▷ X) ≫ (α_ X Y X).hom),
    Category.assoc (η_ X Y ▷ X), ExactPairing.evaluation_coevaluation]
  simp

/-- **The coevaluation is a right unit of the middle pair** (the snake identity of `Y`). -/
theorem pairMidProd_mul_unit : (ρ_ (X ⊗ Y)).inv ≫ ((X ⊗ Y) ◁ η_ X Y) ≫ pairMidProd X Y = 𝟙 (X ⊗ Y) := by
  have h := elemRMul_pairMidProd X Y (η_ X Y)
  rw [elementActR_coevaluation, MonoidalCategory.whiskerLeft_id] at h
  exact h

/-- Left multiplication of an element by the coevaluation is the element. -/
theorem coev_comp_elemRMul_pairMid (y : 𝟙_ C ⟶ X ⊗ Y) : η_ X Y ≫ elemRMul (pairMidProd X Y) y = y := by
  rw [← comp_elemLMul, elemLMul, pairMidProd_unit_mul, Category.comp_id]

/-- **The Frobenius involution of the middle pair is its involution `midStar`.** -/
theorem frobRStar_pairMid (u : 𝟙_ C ⟶ X ⊗ Y) :
    frobRStar d (pairMidProd X Y) (η_ X Y) u = midStar d X Y u := by
  have h1 := adjoint_elemRMul d (pairMidProd_frobenius d X Y) (pairMidProd_mul_unit X Y) (Category.id_comp _) u
  have h2 : d.adjoint (elemRMul (pairMidProd X Y) u) = elemRMul (pairMidProd X Y) (midStar d X Y u) := by
    rw [elemRMul_pairMidProd, elemRMul_pairMidProd, d.adjoint_whiskerLeft, elementActR_midStar]
  rw [← coev_comp_elemRMul_pairMid X Y (frobRStar d (pairMidProd X Y) (η_ X Y) u), ← h1, h2,
    coev_comp_elemRMul_pairMid]

end Pairing

/-- **A multiplicative chart onto an adjoint-closed range carries the involution** (Lemma 15.17). For Frobenius
data `(H, M, U, E)` and `(A, N, V, E_A)` (each with the Frobenius law, the unit law on the right and the adjoint of
the product supported on its projection), a chart `ψ : H → A` multiplicative for the products, with initial
projection `E` (`E ≫ ψ = ψ`) and range projection `P₀`, carries `frobRStar` from `H` to `A` when `P₀` is self-adjoint,
the coproduct of the unit of `A` is graded for `P₀` and the image of the unit of `H` fixes the range by left
multiplication. -/
theorem frobRStar_chart_of_range (d : MonoidalDagger C) {H A : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E : H ⟶ H}
    {N : A ⊗ A ⟶ A} {V : 𝟙_ C ⟶ A} {EA : A ⟶ A} {ψ : H ⟶ A} {P₀ : A ⟶ A}
    (hfrobH : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hEMH : E ≫ d.adjoint M = d.adjoint M) (hUE : U ≫ E = U)
    (hfrobA : (A ◁ d.adjoint N) ≫ (α_ A A A).inv ≫ (N ▷ A) = N ≫ d.adjoint N)
    (hmuA : (ρ_ A).inv ≫ (A ◁ V) ≫ N = EA) (hEMA : EA ≫ d.adjoint N = d.adjoint N)
    (hmul : (ψ ⊗ₘ ψ) ≫ N = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E) (hEψ : E ≫ ψ = ψ)
    (hrange : d.adjoint ψ ≫ ψ = P₀) (hP₀ : d.adjoint P₀ = P₀)
    (hcup : V ≫ d.adjoint N ≫ (A ◁ P₀) = V ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀))
    (hcorner : ∀ y : 𝟙_ C ⟶ A, y ≫ P₀ = y → (U ≫ ψ) ≫ elemRMul N y = y) (b : 𝟙_ C ⟶ H) :
    frobRStar d N V (b ≫ ψ) = frobRStar d M U b ≫ ψ := by
  -- the image lies in the range
  have s1 : (b ≫ ψ) ≫ P₀ = b ≫ ψ := by
    rw [← hrange, Category.assoc, reassoc_of% hiso, hEψ]
  -- the involution keeps the range
  have s2 : frobRStar d N V (b ≫ ψ) ≫ P₀ = frobRStar d N V (b ≫ ψ) := by
    have hx : d.adjoint (b ≫ ψ) = P₀ ≫ d.adjoint (b ≫ ψ) := by
      conv_lhs => rw [← s1]
      rw [d.adjoint_comp, hP₀]
    have hc : ∀ g : A ⊗ A ⟶ A, V ≫ d.adjoint N ≫ (A ◁ P₀) ≫ g =
        V ≫ d.adjoint N ≫ (P₀ ▷ A) ≫ (A ◁ P₀) ≫ g := by
      intro g
      have := congrArg (· ≫ g) hcup
      simp only [Category.assoc, tensorHom_def] at this
      exact this
    symm
    unfold frobRStar
    calc V ≫ d.adjoint N ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (ρ_ A).hom
        = V ≫ d.adjoint N ≫ (A ◁ P₀) ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (ρ_ A).hom := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hx]
      _ = V ≫ d.adjoint N ≫ (P₀ ▷ A) ≫ (A ◁ P₀) ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (ρ_ A).hom := hc _
      _ = V ≫ d.adjoint N ≫ (P₀ ▷ A) ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (ρ_ A).hom := by
          rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← hx]
      _ = V ≫ d.adjoint N ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (P₀ ▷ 𝟙_ C) ≫ (ρ_ A).hom := by
          rw [← whisker_exchange_assoc]
      _ = (V ≫ d.adjoint N ≫ (A ◁ d.adjoint (b ≫ ψ)) ≫ (ρ_ A).hom) ≫ P₀ := by
          rw [rightUnitor_naturality]; simp only [Category.assoc]
  -- the adjoint of the multiplicativity at `b`
  have h1 := congrArg d.adjoint (comp_elemRMul_of_mul hmul b)
  rw [d.adjoint_comp, d.adjoint_comp, adjoint_elemRMul d hfrobA hmuA hEMA,
    adjoint_elemRMul d hfrobH hmuH hEMH] at h1
  have hUR : ∀ c : 𝟙_ C ⟶ H, U ≫ elemRMul M c = c ≫ E := by
    intro c; rw [← comp_elemLMul, elemLMul, humH]
  have h2 : (U ≫ ψ) ≫ elemRMul N (frobRStar d N V (b ≫ ψ)) ≫ d.adjoint ψ ≫ ψ = frobRStar d M U b ≫ ψ := by
    rw [Category.assoc, reassoc_of% h1, reassoc_of% hiso, ← Category.assoc U E, hUE, ← Category.assoc U, hUR,
      Category.assoc, hEψ]
  rw [hrange, ← Category.assoc, hcorner _ s2, s2] at h2
  exact h2

/-- **The `*`-law of the image of a cut of the unit through a chart onto an adjoint-closed range of the middle pair**
(Lemma 15.17): for a chart `ψ : H → X ⊗ Y` as in `frobRStar_chart_of_range` into the middle pair and a
self-adjoint projection `Q` commuting with the product of `H` and supported on `E`, the starred action of
`(U ≫ Q) ≫ ψ` on `Y` is its action. -/
theorem elementActR_star_of_vacuumChart (d : MonoidalDagger C) {H : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H}
    {E Q : H ⟶ H} (X Y : C) [ExactPairing X Y] {ψ : H ⟶ X ⊗ Y} {P₀ : X ⊗ Y ⟶ X ⊗ Y}
    (hfrobH : (H ◁ d.adjoint M) ≫ (α_ H H H).inv ≫ (M ▷ H) = M ≫ d.adjoint M)
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (humH : (λ_ H).inv ≫ (U ▷ H) ≫ M = E)
    (hEMH : E ≫ d.adjoint M = d.adjoint M) (hUE : U ≫ E = U) (hE : d.adjoint E = E)
    (hmul : (ψ ⊗ₘ ψ) ≫ pairMidProd X Y = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E) (hEψ : E ≫ ψ = ψ)
    (hrange : d.adjoint ψ ≫ ψ = P₀) (hP₀ : d.adjoint P₀ = P₀)
    (hcup : η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ ((X ⊗ Y) ◁ P₀) =
      η_ X Y ≫ d.adjoint (pairMidProd X Y) ≫ (P₀ ⊗ₘ P₀))
    (hcorner : ∀ y : 𝟙_ C ⟶ X ⊗ Y, y ≫ P₀ = y → (U ≫ ψ) ≫ elemRMul (pairMidProd X Y) y = y)
    (hQ : d.adjoint Q = Q) (hQM : (H ◁ Q) ≫ M = M ≫ Q) (hQE : Q ≫ E = Q) :
    elementActRStar d X Y ((U ≫ Q) ≫ ψ) = elementActR X Y ((U ≫ Q) ≫ ψ) := by
  apply elementActR_star_of_midStar
  rw [← frobRStar_pairMid, frobRStar_chart_of_range d hfrobH hmuH humH hEMH hUE (pairMidProd_frobenius d X Y)
    (pairMidProd_mul_unit X Y) (Category.id_comp _) hmul hiso hEψ hrange hP₀ hcup hcorner,
    frobRStar_unit_cut d hmuH hE hQ hQM hQE]

end SymPlGH.Decision.Spaces.Pair
