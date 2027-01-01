module

public import SymPlGH.Decision.Spaces.Graded.Presented
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Wrapping by a grading letter

See Section 44. For a grading letter `s` with conjugate `s̄` and a cup `d_s : 1 → s̄ s` with
`d_s^* d_s = λ_s > 0`, the wrap of an object is `F_s(A) = s A s̄` and of a map `F_s(f) = 1_s f 1_{s̄}`
(`Grading.F`, `Grading.Fm`). The comparison `q_{A,B} : F_s(A) F_s(B) → F_s(AB)` contracts the middle pair
`s̄ s` by `d_s^*` (`Grading.mu`, without the normalization `λ_s^{-1/2}`). Proved here:

* `q` is natural in both variables (`mu_natL`, `mu_natR`), `q q^* = λ_s` (`mu_adjoint_mu`: the adjoint of the
  coisometry `q_{A,B}` is a presentation) and `q` is associative (`mu_assoc`);
* the range projection `q^* q` is the product of the two outside actions:
  `q_{A,B}^* q_{A,B} = (ρ_A 1)(1 ℓ_B^*)` with `ρ_A = q_{A,1}`, `ℓ_B = q_{1,B}` (`mu_mu_adjoint`: "Both sides
  insert `d_s d_s^*/λ_s` at the middle pair");
* the outside actions on a product are compressions of those on a factor (`ell_tensor`, `rho_tensor`: the
  two outside actions come from compressing the actions at the two ends, the contractions being disjoint).

All identities are in the order of composition of the category (`f ≫ g` is `g ∘ f`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **A grading letter** (for Lemma 44.1): an object `s`, a conjugate `s̄` and a cup `d_s : 1 → s̄ s` with
`d_s^* d_s = λ_s` a positive real. -/
structure Grading (d : SymPlGH.MonoidalDagger C) where
  s : C
  sb : C
  cup : 𝟙_ C ⟶ sb ⊗ s
  lam : ℝ
  lam_pos : 0 < lam
  cup_iso : cup ≫ d.adjoint cup = (lam : ℂ) • 𝟙 _

namespace Grading

variable {d : SymPlGH.MonoidalDagger C} (g : Grading d)

/-- The wrap `F_s(A) = s (A s̄)`. -/
@[reducible] def F (A : C) : C := g.s ⊗ (A ⊗ g.sb)

/-- The wrap of a map. -/
def Fm {A B : C} (f : A ⟶ B) : g.F A ⟶ g.F B := g.s ◁ (f ▷ g.sb)

/-- The contraction of the middle pair `s̄ s`: `(X s̄)(s Y) → X Y`. -/
def kap (X Y : C) : (X ⊗ g.sb) ⊗ (g.s ⊗ Y) ⟶ X ⊗ Y :=
  (α_ _ _ _).hom ≫ X ◁ ((α_ _ _ _).inv ≫ d.adjoint g.cup ▷ Y ≫ (λ_ Y).hom)

/-- **The comparison** `q_{A,B} : F_s(A) F_s(B) → F_s(AB)`, contracting the middle pair. -/
def mu (A B : C) : g.F A ⊗ g.F B ⟶ g.F (A ⊗ B) :=
  (α_ _ _ _).hom ≫ g.s ◁ (g.kap A (B ⊗ g.sb) ≫ (α_ A B g.sb).inv)

/-- The wrap functor preserves composition. -/
theorem Fm_comp {A B E : C} (f : A ⟶ B) (h : B ⟶ E) : g.Fm (f ≫ h) = g.Fm f ≫ g.Fm h := by
  simp [Fm]

/-- The wrap functor preserves identities. -/
theorem Fm_id (A : C) : g.Fm (𝟙 A) = 𝟙 _ := by simp [Fm]

/-- The wrap functor preserves adjoints. -/
theorem Fm_adjoint {A B : C} (f : A ⟶ B) : g.Fm (d.adjoint f) = d.adjoint (g.Fm f) := by
  simp [Fm, d.adjoint_whiskerLeft, d.adjoint_whiskerRight]

/-- The wrap functor is additive. -/
theorem Fm_add {A B : C} (f h : A ⟶ B) : g.Fm (f + h) = g.Fm f + g.Fm h := by
  simp [Fm, MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add]

/-- The wrap functor commutes with scalar multiplication. -/
theorem Fm_smul {A B : C} (a : ℂ) (f : A ⟶ B) : g.Fm (a • f) = a • g.Fm f := by
  simp [Fm, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- The wrap functor preserves zero maps. -/
theorem Fm_zero {A B : C} : g.Fm (0 : A ⟶ B) = 0 := by simp [Fm]

/-- Naturality of the contraction in its right variable. -/
theorem kap_natR (X : C) {Y Y' : C} (h : Y ⟶ Y') :
    g.kap X Y ≫ X ◁ h = (X ⊗ g.sb) ◁ (g.s ◁ h) ≫ g.kap X Y' := by
  unfold kap
  simp only [Category.assoc, ← whiskerLeft_comp, associator_naturality_right_assoc]
  congr 2
  simp only [← leftUnitor_naturality, whisker_exchange_assoc, associator_inv_naturality_right_assoc]

/-- Naturality of the contraction in its left variable. -/
theorem kap_natL {X X' : C} (f : X ⟶ X') (Y : C) :
    g.kap X Y ≫ f ▷ Y = (f ▷ g.sb) ▷ (g.s ⊗ Y) ≫ g.kap X' Y := by
  unfold kap
  simp only [Category.assoc, associator_naturality_left_assoc]
  rw [← whisker_exchange]

/-- The tensor structure map of the wrap functor is natural in the left factor. -/
theorem mu_natL {A A' : C} (f : A ⟶ A') (B : C) :
    g.mu A B ≫ g.Fm (f ▷ B) = g.Fm f ▷ g.F B ≫ g.mu A' B := by
  unfold mu Fm
  simp only [Category.assoc, ← whiskerLeft_comp, associator_naturality_middle_assoc]
  congr 2
  rw [← associator_inv_naturality_left, ← Category.assoc, kap_natL, Category.assoc]

/-- The tensor structure map of the wrap functor is natural in the right factor. -/
theorem mu_natR (A : C) {B B' : C} (h : B ⟶ B') :
    g.mu A B ≫ g.Fm (A ◁ h) = g.F A ◁ g.Fm h ≫ g.mu A B' := by
  unfold mu Fm
  simp only [Category.assoc, ← whiskerLeft_comp, associator_naturality_right_assoc]
  congr 2
  rw [← associator_inv_naturality_middle, ← Category.assoc, kap_natR, Category.assoc]

/-- The adjoint of the wrap product is the cup inserted between the factors. -/
theorem adjoint_mu (A B : C) : d.adjoint (g.mu A B) =
    g.s ◁ ((α_ A B g.sb).hom ≫ A ◁ ((λ_ _).inv ≫ g.cup ▷ (B ⊗ g.sb) ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
  simp [mu, kap, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    d.adjoint_leftUnitor, d.adjoint_adjoint, adjoint_assoc_inv]

/-- `q q^* = λ_s`: the adjoint of the comparison is an isometry up to `λ_s`. -/
theorem adjoint_mu_mu (A B : C) : d.adjoint (g.mu A B) ≫ g.mu A B = (g.lam : ℂ) • 𝟙 _ := by
  rw [adjoint_mu]
  unfold mu kap
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, g.cup_iso]
  simp [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]

/-- The map `kap` at a tensor on the left is `kap` at the second factor between associators. -/
theorem kap_tensorL (A B Y : C) : g.kap (A ⊗ B) Y =
    (α_ A B g.sb).hom ▷ (g.s ⊗ Y) ≫ (α_ A (B ⊗ g.sb) (g.s ⊗ Y)).hom ≫ A ◁ g.kap B Y ≫
      (α_ A B Y).inv := by
  unfold kap
  monoidal

/-- The map `kap` at a tensor on the right is `kap` at the first factor between associators. -/
theorem kap_tensorR (A W Z : C) : g.kap A (W ⊗ Z) =
    (A ⊗ g.sb) ◁ (α_ g.s W Z).inv ≫ (α_ (A ⊗ g.sb) (g.s ⊗ W) Z).inv ≫ g.kap A W ▷ Z ≫
      (α_ A W Z).hom := by
  unfold kap
  monoidal

/-- **Associativity of the comparison.** -/
theorem mu_assoc (A B E : C) :
    g.mu A B ▷ g.F E ≫ g.mu (A ⊗ B) E ≫ g.Fm (α_ A B E).hom =
      (α_ (g.F A) (g.F B) (g.F E)).hom ≫ g.F A ◁ g.mu B E ≫ g.mu A (B ⊗ E) := by
  have hR : (α_ (g.F A) (g.F B) (g.F E)).hom ≫ g.F A ◁ g.mu B E ≫ g.mu A (B ⊗ E) =
      𝟙 _ ⊗≫ g.s ◁ ((A ⊗ g.sb) ◁ (g.s ◁ (g.kap B (E ⊗ g.sb) ≫ (α_ B E g.sb).inv)) ≫
        g.kap A ((B ⊗ E) ⊗ g.sb) ≫ (α_ A (B ⊗ E) g.sb).inv) ⊗≫ 𝟙 _ := by
    unfold mu
    monoidal
  have hN : (A ⊗ g.sb) ◁ (g.s ◁ (g.kap B (E ⊗ g.sb) ≫ (α_ B E g.sb).inv)) ≫
      g.kap A ((B ⊗ E) ⊗ g.sb) ≫ (α_ A (B ⊗ E) g.sb).inv =
      g.kap A ((B ⊗ g.sb) ⊗ (g.s ⊗ (E ⊗ g.sb))) ≫ A ◁ (g.kap B (E ⊗ g.sb) ≫ (α_ B E g.sb).inv) ≫
        (α_ A (B ⊗ E) g.sb).inv := by
    rw [← Category.assoc, ← kap_natR, Category.assoc]
  rw [hR, hN]
  unfold mu Fm
  rw [g.kap_tensorL A B (E ⊗ g.sb), g.kap_tensorR A (B ⊗ g.sb) (g.s ⊗ (E ⊗ g.sb))]
  monoidal

/-- The right outside action `ρ_A = q_{A,1}`. -/
def rho (A : C) : g.F A ⊗ g.F (𝟙_ C) ⟶ g.F A := g.mu A (𝟙_ C) ≫ g.Fm (ρ_ A).hom

/-- The left outside action `ℓ_B = q_{1,B}`. -/
def ell (B : C) : g.F (𝟙_ C) ⊗ g.F B ⟶ g.F B := g.mu (𝟙_ C) B ≫ g.Fm (λ_ B).hom

/-- The cup and its adjoint exchange around the strand pair. -/
theorem cup_exchange :
    (ρ_ (g.sb ⊗ g.s)).inv ≫ (g.sb ⊗ g.s) ◁ g.cup ≫ d.adjoint g.cup ▷ (g.sb ⊗ g.s) ≫
      (λ_ (g.sb ⊗ g.s)).hom = d.adjoint g.cup ≫ g.cup := by
  rw [whisker_exchange_assoc]
  monoidal

/-- **The range projection of `q^*` is the product of the outside actions** (Section 44):
`q_{A,B}^* q_{A,B} = (ρ_A 1)(1 ℓ_B^*)`. -/
theorem mu_mu_adjoint (A B : C) : g.mu A B ≫ d.adjoint (g.mu A B) =
    g.F A ◁ d.adjoint (g.ell B) ≫ (α_ _ _ _).inv ≫ g.rho A ▷ g.F B := by
  have hL : g.mu A B ≫ d.adjoint (g.mu A B) = 𝟙 _ ⊗≫
      (g.s ⊗ A) ◁ ((d.adjoint g.cup ≫ g.cup) ▷ (B ⊗ g.sb)) ⊗≫ 𝟙 _ := by
    rw [adjoint_mu]; unfold mu kap; monoidal
  have hR : g.F A ◁ d.adjoint (g.ell B) ≫ (α_ _ _ _).inv ≫ g.rho A ▷ g.F B = 𝟙 _ ⊗≫
      (g.s ⊗ A) ◁ (((ρ_ (g.sb ⊗ g.s)).inv ≫ (g.sb ⊗ g.s) ◁ g.cup ≫ d.adjoint g.cup ▷ (g.sb ⊗ g.s) ≫
        (λ_ (g.sb ⊗ g.s)).hom) ▷ (B ⊗ g.sb)) ⊗≫ 𝟙 _ := by
    unfold ell rho
    rw [d.adjoint_comp, adjoint_mu, ← Fm_adjoint]
    unfold mu kap Fm
    simp only [d.adjoint_leftUnitor]
    monoidal
  rw [hL, hR, cup_exchange]

/-- **The left action on a product** is the compression of the left action on its first factor. -/
theorem ell_tensor (A B : C) : g.F (𝟙_ C) ◁ g.mu A B ≫ g.ell (A ⊗ B) =
    (α_ _ _ _).inv ≫ g.ell A ▷ g.F B ≫ g.mu A B := by
  have h3 := g.mu_assoc (𝟙_ C) A B
  have hu : (α_ (𝟙_ C) A B).hom ≫ (λ_ (A ⊗ B)).hom = (λ_ A).hom ▷ B := by monoidal
  unfold ell
  rw [← Category.assoc, ← cancel_epi (α_ (g.F (𝟙_ C)) (g.F A) (g.F B)).hom]
  simp only [Category.assoc]
  rw [← reassoc_of% h3, ← Fm_comp, hu, mu_natL, comp_whiskerRight_assoc]
  simp

/-- **The right action on a product** is the compression of the right action on its last factor. -/
theorem rho_tensor (A B : C) : g.mu A B ▷ g.F (𝟙_ C) ≫ g.rho (A ⊗ B) =
    (α_ _ _ _).hom ≫ g.F A ◁ g.rho B ≫ g.mu A B := by
  have h3 := g.mu_assoc A B (𝟙_ C)
  have hu : (α_ A B (𝟙_ C)).hom ≫ A ◁ (ρ_ B).hom = (ρ_ (A ⊗ B)).hom := by monoidal
  unfold rho
  rw [← hu, Fm_comp, reassoc_of% h3, mu_natR, whiskerLeft_comp_assoc]

end Grading

end SymPlGH.Decision.Spaces.Graded
