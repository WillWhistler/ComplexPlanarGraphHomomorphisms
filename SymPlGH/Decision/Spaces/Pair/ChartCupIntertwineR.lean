module

public import SymPlGH.Decision.Spaces.Pair.ChartCupIntertwine
public import SymPlGH.Decision.Spaces.Pair.ChartSubalgebraStar

/-!
# The intertwining of the Frobenius cups through right multiplication by the image of the unit (Lemma 15.17)

See Lemma 15.17.

* `elemRMul_comp_adjoint`: under the Frobenius law `(N† ▷ A) α (A ◁ N) = N N†`, the coproduct after right
  multiplication by an element is the coproduct followed by right multiplication on the second leg;
* `pairMidProd_frobenius_left`: the middle pair of an exact pairing has this Frobenius law;
* `frobRStar_pairMid_fixed`: an element of a middle pair obeying the `*`-law is fixed by the Frobenius involution;
* `elemRMul_comp_range`: right multiplication by the image `U ψ` of the unit fixes the range, after the range, when it
  is self-adjoint, i.e. when `U ψ` is fixed by the involution of `A`;
* `chart_cup_intertwine_right`: **`V N† (A ◁ ψ†) = U M† (ψ ▷ H)`**, with the hypothesis on the image of the unit
  carried by right multiplication (`chart_cup_intertwine` carries it by left multiplication).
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

/-- The adjoint of a tensor product of maps is the tensor product of their adjoints. -/
private theorem adjoint_tensorHom_r (d : MonoidalDagger C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    d.adjoint (f ⊗ₘ g) = d.adjoint f ⊗ₘ d.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight,
    MonoidalCategory.tensorHom_def']

/-- **The coproduct after right multiplication by an element** is the coproduct followed by right multiplication on
the second leg (the Frobenius law `(N† ▷ A) α (A ◁ N) = N N†`). -/
theorem elemRMul_comp_adjoint (d : MonoidalDagger C) {A : C} {N : A ⊗ A ⟶ A}
    (hfrob : (d.adjoint N ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ N) = N ≫ d.adjoint N) (a : 𝟙_ C ⟶ A) :
    elemRMul N a ≫ d.adjoint N = d.adjoint N ≫ (A ◁ elemRMul N a) := by
  have e1 : elemRMul N a ≫ d.adjoint N =
      (ρ_ A).inv ≫ (A ◁ a) ≫ (d.adjoint N ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ N) := by
    rw [hfrob]; simp only [elemRMul, Category.assoc]
  have e2 : (A ◁ a) ≫ (d.adjoint N ▷ A) = (d.adjoint N ▷ 𝟙_ C) ≫ ((A ⊗ A) ◁ a) :=
    MonoidalCategory.whisker_exchange _ _
  have e3 : (ρ_ A).inv ≫ (d.adjoint N ▷ 𝟙_ C) = d.adjoint N ≫ (ρ_ (A ⊗ A)).inv :=
    (MonoidalCategory.rightUnitor_inv_naturality _).symm
  have e4 : (ρ_ (A ⊗ A)).inv ≫ ((A ⊗ A) ◁ a) ≫ (α_ A A A).hom ≫ (A ◁ N) = A ◁ elemRMul N a := by
    unfold elemRMul
    simp only [MonoidalCategory.whiskerLeft_comp]
    monoidal
  rw [e1, reassoc_of% e2, reassoc_of% e3, e4]

section Pairing

variable (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y]

/-- **The middle pair has the Frobenius law on the other side**: `(N† ▷ A) α (A ◁ N) = N N†`. -/
theorem pairMidProd_frobenius_left :
    (d.adjoint (pairMidProd X Y) ▷ (X ⊗ Y)) ≫ (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫ ((X ⊗ Y) ◁ pairMidProd X Y) =
      pairMidProd X Y ≫ d.adjoint (pairMidProd X Y) := by
  have ha : ∀ A B D : C, d.adjoint (α_ A B D).inv = (α_ A B D).hom := fun A B D => by
    rw [← d.adjoint_associator, d.adjoint_adjoint]
  have ex : (d.adjoint (ε_ X Y) ▷ (Y ⊗ X)) ≫ ((Y ⊗ X) ◁ ε_ X Y) =
      (𝟙_ C ◁ ε_ X Y) ≫ (d.adjoint (ε_ X Y) ▷ 𝟙_ C) :=
    (MonoidalCategory.whisker_exchange (d.adjoint (ε_ X Y)) (ε_ X Y)).symm
  have hu : (𝟙_ C ◁ ε_ X Y) ≫ (d.adjoint (ε_ X Y) ▷ 𝟙_ C) =
      (λ_ (Y ⊗ X)).hom ≫ ε_ X Y ≫ d.adjoint (ε_ X Y) ≫ (ρ_ (Y ⊗ X)).inv := by
    have a1 : 𝟙_ C ◁ ε_ X Y = (λ_ (Y ⊗ X)).hom ≫ ε_ X Y ≫ (λ_ (𝟙_ C)).inv := by
      rw [← MonoidalCategory.leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    have a2 : d.adjoint (ε_ X Y) ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ≫ d.adjoint (ε_ X Y) ≫ (ρ_ (Y ⊗ X)).inv := by
      rw [← MonoidalCategory.rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [a1, a2]
    simp only [Category.assoc, MonoidalCategory.unitors_inv_equal, Iso.inv_hom_id_assoc]
  have l : (d.adjoint (pairMidProd X Y) ▷ (X ⊗ Y)) ≫ (α_ (X ⊗ Y) (X ⊗ Y) (X ⊗ Y)).hom ≫
      ((X ⊗ Y) ◁ pairMidProd X Y) =
      𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗≫ (X ◁ (((d.adjoint (ε_ X Y) ▷ (Y ⊗ X)) ≫ ((Y ⊗ X) ◁ ε_ X Y)) ▷ Y)) ⊗≫
        𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
    unfold pairMidProd
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ha,
      d.adjoint_leftUnitor]
    monoidal
  have r : pairMidProd X Y ≫ d.adjoint (pairMidProd X Y) =
      𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗≫
        (X ◁ (((λ_ (Y ⊗ X)).hom ≫ ε_ X Y ≫ d.adjoint (ε_ X Y) ≫ (ρ_ (Y ⊗ X)).inv) ▷ Y)) ⊗≫
        𝟙 ((X ⊗ Y) ⊗ (X ⊗ Y)) := by
    unfold pairMidProd
    simp only [d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator, ha,
      d.adjoint_leftUnitor]
    monoidal
  rw [l, r, ex, hu]

/-- **An element of the middle pair obeying the `*`-law is fixed by the Frobenius involution.** -/
theorem frobRStar_pairMid_fixed (u : 𝟙_ C ⟶ X ⊗ Y) (h : elementActRStar d X Y u = elementActR X Y u) :
    frobRStar d (pairMidProd X Y) (η_ X Y) u = u := by
  rw [frobRStar_pairMid, midStar, h, ← elemRMul_pairMidProd, coev_comp_elemRMul_pairMid]

end Pairing

/-- **Right multiplication by the image of the unit fixes the range from the right** when the image of the unit is
fixed by the involution of `A`: `R_(U ψ) P₀ = P₀`. -/
theorem elemRMul_comp_range (d : MonoidalDagger C) {H A : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H} {E : H ⟶ H}
    {N : A ⊗ A ⟶ A} {V : 𝟙_ C ⟶ A} {EA : A ⟶ A} {ψ : H ⟶ A}
    (hmuH : (ρ_ H).inv ≫ (H ◁ U) ≫ M = E) (hEψ : E ≫ ψ = ψ) (hmul : (ψ ⊗ₘ ψ) ≫ N = M ≫ ψ)
    (hfrobA : (A ◁ d.adjoint N) ≫ (α_ A A A).inv ≫ (N ▷ A) = N ≫ d.adjoint N)
    (hmuA : (ρ_ A).inv ≫ (A ◁ V) ≫ N = EA) (hEMA : EA ≫ d.adjoint N = d.adjoint N)
    (hfix : frobRStar d N V (U ≫ ψ) = U ≫ ψ) :
    elemRMul N (U ≫ ψ) ≫ (d.adjoint ψ ≫ ψ) = d.adjoint ψ ≫ ψ := by
  have h1 : ψ ≫ elemRMul N (U ≫ ψ) = ψ := by
    rw [comp_elemRMul_of_mul hmul U]
    exact (congrArg (· ≫ ψ) hmuH).trans hEψ
  have hadj : d.adjoint (elemRMul N (U ≫ ψ)) = elemRMul N (U ≫ ψ) := by
    rw [adjoint_elemRMul d hfrobA hmuA hEMA, hfix]
  have h2 := congrArg d.adjoint (congrArg (d.adjoint ψ ≫ ·) h1)
  simp only [d.adjoint_comp, d.adjoint_adjoint, hadj, Category.assoc] at h2
  exact h2

/-- **A multiplicative chart onto a cup-invariant range intertwines the Frobenius cups** (Lemma 15.17), with
the image of the unit fixing the range by right multiplication: `V N† (A ◁ ψ†) = U M† (ψ ▷ H)`. -/
theorem chart_cup_intertwine_right (d : MonoidalDagger C) {H A : C} {M : H ⊗ H ⟶ H} {U : 𝟙_ C ⟶ H}
    {N : A ⊗ A ⟶ A} {V : 𝟙_ C ⟶ A} {EA : A ⟶ A} {ψ : H ⟶ A} {E' : H ⟶ H} {P₀ : A ⟶ A}
    (hmul : (ψ ⊗ₘ ψ) ≫ N = M ≫ ψ) (hiso : ψ ≫ d.adjoint ψ = E') (hE'ψ : E' ≫ ψ = ψ)
    (hE'a : d.adjoint E' = E') (hE'L : (E' ▷ H) ≫ M = M ≫ E') (hE'R : (H ◁ E') ≫ M = M ≫ E')
    (hrange : d.adjoint ψ ≫ ψ = P₀)
    (hcup : V ≫ d.adjoint N ≫ (A ◁ P₀) = V ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀))
    (hfrobA' : (d.adjoint N ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ N) = N ≫ d.adjoint N)
    (humA : (λ_ A).inv ≫ (V ▷ A) ≫ N = EA) (hEMA : EA ≫ d.adjoint N = d.adjoint N)
    (hRP : elemRMul N (U ≫ ψ) ≫ P₀ = P₀) :
    V ≫ d.adjoint N ≫ (A ◁ d.adjoint ψ) = U ≫ d.adjoint M ≫ (ψ ▷ H) := by
  have hψa : d.adjoint ψ ≫ E' = d.adjoint ψ := by
    have h := congrArg d.adjoint hE'ψ
    rwa [d.adjoint_comp, hE'a] at h
  have hs1 : P₀ ≫ d.adjoint ψ = d.adjoint ψ := by
    rw [← hrange, Category.assoc, hiso, hψa]
  have hML : d.adjoint M ≫ (E' ▷ H) = E' ≫ d.adjoint M := by
    have h := congrArg d.adjoint hE'L
    rwa [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerRight, hE'a] at h
  have hMR : d.adjoint M ≫ (H ◁ E') = E' ≫ d.adjoint M := by
    have h := congrArg d.adjoint hE'R
    rwa [d.adjoint_comp, d.adjoint_comp, d.adjoint_whiskerLeft, hE'a] at h
  have hmulA : d.adjoint ψ ≫ d.adjoint M = d.adjoint N ≫ (d.adjoint ψ ⊗ₘ d.adjoint ψ) := by
    have h := congrArg d.adjoint hmul
    rw [d.adjoint_comp, d.adjoint_comp, adjoint_tensorHom_r] at h
    exact h.symm
  have t1 : (E' ▷ H) ≫ (ψ ⊗ₘ ψ) = ψ ⊗ₘ ψ := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.comp_whiskerRight_assoc, hE'ψ]
  have t2 : (d.adjoint ψ ⊗ₘ d.adjoint ψ) ≫ (ψ ⊗ₘ ψ) = P₀ ⊗ₘ P₀ := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, hrange]
  have hs3 : U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = U ≫ ψ ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀) := by
    calc U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = U ≫ (d.adjoint M ≫ (E' ▷ H)) ≫ (ψ ⊗ₘ ψ) := by
          rw [Category.assoc, t1]
      _ = U ≫ E' ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) := by rw [hML, Category.assoc]
      _ = U ≫ ψ ≫ (d.adjoint ψ ≫ d.adjoint M) ≫ (ψ ⊗ₘ ψ) := by
          rw [← hiso]; simp only [Category.assoc]
      _ = U ≫ ψ ≫ d.adjoint N ≫ (P₀ ⊗ₘ P₀) := by
          rw [hmulA, Category.assoc, t2]
  have hL : elemLMul N V = EA := humA
  have hs4 : (U ≫ ψ) ≫ d.adjoint N = V ≫ d.adjoint N ≫ (A ◁ elemRMul N (U ≫ ψ)) := by
    calc (U ≫ ψ) ≫ d.adjoint N = (U ≫ ψ) ≫ EA ≫ d.adjoint N := by rw [hEMA]
      _ = (V ≫ elemRMul N (U ≫ ψ)) ≫ d.adjoint N := by
          rw [← comp_elemLMul N V (U ≫ ψ), hL]; simp only [Category.assoc]
      _ = V ≫ d.adjoint N ≫ (A ◁ elemRMul N (U ≫ ψ)) := by
          rw [Category.assoc, elemRMul_comp_adjoint d hfrobA']
  have t5 : (A ◁ elemRMul N (U ≫ ψ)) ≫ (P₀ ⊗ₘ P₀) = P₀ ⊗ₘ P₀ := by
    rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, hRP]
  have key : U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) = V ≫ d.adjoint N ≫ (A ◁ P₀) := by
    have h4 := congrArg (· ≫ (P₀ ⊗ₘ P₀)) hs4
    simp only [Category.assoc] at h4
    rw [hs3, h4, t5, hcup]
  have t6 : (ψ ⊗ₘ ψ) ≫ (A ◁ d.adjoint ψ) = (H ◁ E') ≫ (ψ ▷ H) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← MonoidalCategory.whisker_exchange,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hiso]
  calc V ≫ d.adjoint N ≫ (A ◁ d.adjoint ψ) = V ≫ d.adjoint N ≫ (A ◁ P₀) ≫ (A ◁ d.adjoint ψ) := by
        rw [← MonoidalCategory.whiskerLeft_comp, hs1]
    _ = U ≫ d.adjoint M ≫ (ψ ⊗ₘ ψ) ≫ (A ◁ d.adjoint ψ) := by
        have kk := congrArg (· ≫ (A ◁ d.adjoint ψ)) key
        simp only [Category.assoc] at kk
        exact kk.symm
    _ = U ≫ E' ≫ d.adjoint M ≫ (ψ ▷ H) := by rw [t6, reassoc_of% hMR]
    _ = U ≫ d.adjoint M ≫ (ψ ▷ H) := by
        rw [← reassoc_of% hML, ← MonoidalCategory.comp_whiskerRight, hE'ψ]

end SymPlGH.Decision.Spaces.Pair
