module

public import SymPlGH.Decision.Spaces.Pair.BalSwap
public import SymPlGH.Decision.Spaces.Pair.BimFunctor

/-!
# Realized maps in the balanced word category

Theorem 44.4 (the unit, its adjoint, the free presentations and the decoding are native on the
ambient legs) with Section 43 (the balanced product, its unitary identifications suppressed). A realization
`Gk` of a category in bimodules, read on the words in letters `Λ n` and carried along unitary isomorphisms `v n` of
the realized letters with letters `A n`, is a word functor into the balanced word category on the letters `A`
(`natΦ`). A map of the balanced word category is **realized** (`NatB`) when it is the image of a map between the
words of its letters. Realized maps are closed under composition, tensor products and whiskerings, adjoints, linear
combinations, identities, identifications of equal objects and the coherence maps (`NatB.map_closed`: they form a
`MapClosed` class of maps).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

/-! ### Identifications of equal objects -/

section Casts

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]

/-- The tensor of two maps conjugated by identifications is the tensor of the maps conjugated by
    the tensor identifications. -/
theorem tensor_conj {X X₀ Y Y₀ X' X₀' Y' Y₀' : C} (p : X = X₀) (q : Y₀ = Y) (p' : X' = X₀') (q' : Y₀' = Y')
    (φ : X₀ ⟶ Y₀) (χ : X₀' ⟶ Y₀') :
    (eqToHom p ≫ φ ≫ eqToHom q) ⊗ₘ (eqToHom p' ≫ χ ≫ eqToHom q') =
      eqToHom (by rw [p, p']) ≫ (φ ⊗ₘ χ) ≫ eqToHom (by rw [q, q']) := by
  subst p q p' q'
  simp

/-- The adjoint of a map conjugated by identifications is the adjoint conjugated by the reversed
    identifications. -/
theorem adjoint_conj (d : MonoidalDagger C) {X X₀ Y Y₀ : C} (p : X = X₀) (q : Y₀ = Y) (φ : X₀ ⟶ Y₀) :
    d.adjoint (eqToHom p ≫ φ ≫ eqToHom q) = eqToHom q.symm ≫ d.adjoint φ ≫ eqToHom p.symm := by
  subst p q
  simp

/-- The associator at objects equal to `X, Y, Z` is the associator at `X, Y, Z` conjugated by
    identifications. -/
theorem associator_conj {X Y Z X' Y' Z' : C} (hX : X' = X) (hY : Y' = Y) (hZ : Z' = Z) :
    (α_ X' Y' Z').hom = eqToHom (by rw [hX, hY, hZ]) ≫ (α_ X Y Z).hom ≫ eqToHom (by rw [hX, hY, hZ]) := by
  subst hX hY hZ
  simp

/-- The left unitor at an object equal to `X` is the left unitor at `X` conjugated by
    identifications. -/
theorem leftUnitor_conj {X X' : C} (hX : X' = X) :
    (λ_ X').hom = eqToHom (by rw [hX]) ≫ (λ_ X).hom ≫ eqToHom hX.symm := by
  subst hX
  simp

/-- The right unitor at an object equal to `X` is the right unitor at `X` conjugated by
    identifications. -/
theorem rightUnitor_conj {X X' : C} (hX : X' = X) :
    (ρ_ X').hom = eqToHom (by rw [hX]) ≫ (ρ_ X).hom ≫ eqToHom hX.symm := by
  subst hX
  simp

end Casts

/-! ### The words of the letters of the balanced word category -/

section Letters

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {A : ℕ → BimCat F}

/-- **Every object of the balanced word category is the word of its letters.** -/
theorem real_cLet : ∀ X : Word ℕ, real (cLet id A) X = (⟨X⟩ : BalObj A)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => by
    show real (cLet id A) X ⊗ real (cLet id A) Y = _
    rw [real_cLet X, real_cLet Y]
    rfl

end Letters

/-! ### Classes of maps closed under the operations of the balanced word category -/

section Closed

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {A : ℕ → BimCat F}

/-- **A class of maps of the balanced word category closed under its operations**: compositions, tensor products,
adjoints, linear combinations, identities, identifications of equal objects and the coherence maps. -/
structure MapClosed (P : ∀ {X Y : BalObj A}, (X ⟶ Y) → Prop) : Prop where
  comp : ∀ {X Y Z : BalObj A} {φ : X ⟶ Y} {χ : Y ⟶ Z}, P φ → P χ → P (φ ≫ χ)
  id : ∀ X : BalObj A, P (𝟙 X)
  eqToHom : ∀ {X Y : BalObj A} (h : X = Y), P (eqToHom h)
  add : ∀ {X Y : BalObj A} {φ χ : X ⟶ Y}, P φ → P χ → P (φ + χ)
  smul : ∀ {X Y : BalObj A} {φ : X ⟶ Y} (c : ℂ), P φ → P (c • φ)
  zero : ∀ {X Y : BalObj A}, P (0 : X ⟶ Y)
  adjoint : ∀ {X Y : BalObj A} {φ : X ⟶ Y}, P φ → P ((BalObj.monoidalDagger A).adjoint φ)
  tensor : ∀ {X Y X' Y' : BalObj A} {φ : X ⟶ Y} {χ : X' ⟶ Y'}, P φ → P χ → P (φ ⊗ₘ χ)
  associator : ∀ X Y Z : BalObj A, P (α_ X Y Z).hom
  leftUnitor : ∀ X : BalObj A, P (λ_ X).hom
  rightUnitor : ∀ X : BalObj A, P (ρ_ X).hom

namespace MapClosed

variable {P : ∀ {X Y : BalObj A}, (X ⟶ Y) → Prop} (hP : MapClosed P)
include hP

/-- The property is closed under left whiskering. -/
theorem whiskerLeft (Z : BalObj A) {X Y : BalObj A} {φ : X ⟶ Y} (h : P φ) : P (Z ◁ φ) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact hP.tensor (hP.id Z) h

/-- The property is closed under right whiskering. -/
theorem whiskerRight {X Y : BalObj A} {φ : X ⟶ Y} (h : P φ) (Z : BalObj A) : P (φ ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact hP.tensor h (hP.id Z)

/-- The inverse associator has the property. -/
theorem associator_inv (X Y Z : BalObj A) : P (α_ X Y Z).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_associator]
  exact hP.adjoint (hP.associator X Y Z)

/-- The inverse left unitor has the property. -/
theorem leftUnitor_inv (X : BalObj A) : P (λ_ X).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_leftUnitor]
  exact hP.adjoint (hP.leftUnitor X)

/-- The inverse right unitor has the property. -/
theorem rightUnitor_inv (X : BalObj A) : P (ρ_ X).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_rightUnitor]
  exact hP.adjoint (hP.rightUnitor X)

/-- The property is closed under finite sums. -/
theorem sum {X Y : BalObj A} {ι : Type*} (s : Finset ι) {φ : ι → (X ⟶ Y)} (h : ∀ i ∈ s, P (φ i)) :
    P (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hP.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hP.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end MapClosed

end Closed

/-! ### The realized words -/

section Realized

variable {K' : Type u} [Category.{v} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Gk : BimFunctor dK F) (Λ : ℕ → K') {A : ℕ → BimCat F} (vs : ∀ n, Gk.obj (Λ n) ≅ A n)
  (hv : UnitaryIsos (A₀ := fun n => Gk.obj (Λ n)) vs)

/-- **The realized words in the balanced word category on the letters `A`**: the realization `Gk` read on the words
in the letters `Λ n`, carried along the unitary isomorphisms `vs n` of the realized letters with the letters `A n`. -/
def natΦ : WordFunctor dK (BalObj.monoidalDagger A) Λ (cLet id A) :=
  wfSwap (c := id) (A₀ := fun n => Gk.obj (Λ n)) (v := vs) (Gk.toWord Λ).strictify hv

/-- The image of a map: the realized map between the iterated balanced products. -/
theorem natΦ_map {X Y : Word ℕ} (f : real Λ X ⟶ real Λ Y) :
    BalObj.hom ((natΦ Gk Λ vs hv).map f) = (swapIso id vs X).inv ≫ (((Gk.toWord Λ).tau X).inv ≫ Gk.map f ≫
      ((Gk.toWord Λ).tau Y).hom) ≫ (swapIso id vs Y).hom :=
  rfl

/-- **A realized map of the balanced word category**: the image of a map between the words of its letters. -/
def NatB {X Y : BalObj A} (φ : X ⟶ Y) : Prop :=
  ∃ f : real Λ X.word ⟶ real Λ Y.word,
    (natΦ Gk Λ vs hv).map f = eqToHom (real_cLet X.word) ≫ φ ≫ eqToHom (real_cLet Y.word).symm

variable {Gk Λ vs hv}

/-- The image of a map between natural words under the natural word functor, conjugated by
    identifications, is a natural map. -/
theorem NatB.of_map {X Y : Word ℕ} (f : real Λ X ⟶ real Λ Y) :
    NatB Gk Λ vs hv (eqToHom (real_cLet X).symm ≫ (natΦ Gk Λ vs hv).map f ≫ eqToHom (real_cLet Y)) :=
  ⟨f, by simp⟩

/-- Natural maps are closed under composition. -/
theorem NatB.comp {X Y Z : BalObj A} {φ : X ⟶ Y} {χ : Y ⟶ Z} (h₁ : NatB Gk Λ vs hv φ) (h₂ : NatB Gk Λ vs hv χ) :
    NatB Gk Λ vs hv (φ ≫ χ) := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ≫ g, ?_⟩
  rw [(natΦ Gk Λ vs hv).map_comp, hf, hg]
  simp

/-- Identities are natural maps. -/
theorem NatB.id (X : BalObj A) : NatB Gk Λ vs hv (𝟙 X) :=
  ⟨𝟙 _, by rw [(natΦ Gk Λ vs hv).map_id]; simp⟩

/-- Identifications between equal objects are natural maps. -/
theorem NatB.eqToHom {X Y : BalObj A} (h : X = Y) : NatB Gk Λ vs hv (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact NatB.id X

/-- Natural maps are closed under addition. -/
theorem NatB.add {X Y : BalObj A} {φ χ : X ⟶ Y} (h₁ : NatB Gk Λ vs hv φ) (h₂ : NatB Gk Λ vs hv χ) :
    NatB Gk Λ vs hv (φ + χ) := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f + g, ?_⟩
  rw [map_add, hf, hg, Preadditive.add_comp, Preadditive.comp_add]

/-- Natural maps are closed under scalar multiplication. -/
theorem NatB.smul {X Y : BalObj A} {φ : X ⟶ Y} (c : ℂ) (h : NatB Gk Λ vs hv φ) : NatB Gk Λ vs hv (c • φ) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨c • f, ?_⟩
  rw [map_smul, hf, Linear.smul_comp, Linear.comp_smul]

/-- Zero maps are natural maps. -/
theorem NatB.zero {X Y : BalObj A} : NatB Gk Λ vs hv (0 : X ⟶ Y) := by
  refine ⟨0, ?_⟩
  rw [map_zero, Limits.zero_comp, Limits.comp_zero]

/-- Natural maps are closed under finite sums. -/
theorem NatB.sum {X Y : BalObj A} {ι : Type*} (s : Finset ι) {φ : ι → (X ⟶ Y)} (h : ∀ i ∈ s, NatB Gk Λ vs hv (φ i)) :
    NatB Gk Λ vs hv (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact NatB.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact NatB.add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Natural maps are closed under adjoints. -/
theorem NatB.adjoint {X Y : BalObj A} {φ : X ⟶ Y} (h : NatB Gk Λ vs hv φ) :
    NatB Gk Λ vs hv ((BalObj.monoidalDagger A).adjoint φ) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨dK.adjoint f, ?_⟩
  rw [(natΦ Gk Λ vs hv).map_adjoint, hf]
  exact adjoint_conj (BalObj.monoidalDagger A) _ _ φ

/-- Natural maps are closed under tensor products. -/
theorem NatB.tensor {X Y X' Y' : BalObj A} {φ : X ⟶ Y} {χ : X' ⟶ Y'} (h₁ : NatB Gk Λ vs hv φ)
    (h₂ : NatB Gk Λ vs hv χ) : NatB Gk Λ vs hv (φ ⊗ₘ χ) := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ⊗ₘ g, ?_⟩
  refine ((natΦ Gk Λ vs hv).map_tensor (X := X.word) (Y := Y.word) (X' := X'.word) (Y' := Y'.word) f g).trans ?_
  rw [hf, hg]
  exact tensor_conj _ _ _ _ φ χ

/-- Natural maps are closed under left whiskering. -/
theorem NatB.whiskerLeft (Z : BalObj A) {X Y : BalObj A} {φ : X ⟶ Y} (h : NatB Gk Λ vs hv φ) :
    NatB Gk Λ vs hv (Z ◁ φ) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact NatB.tensor (NatB.id Z) h

/-- Natural maps are closed under right whiskering. -/
theorem NatB.whiskerRight {X Y : BalObj A} {φ : X ⟶ Y} (h : NatB Gk Λ vs hv φ) (Z : BalObj A) :
    NatB Gk Λ vs hv (φ ▷ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact NatB.tensor h (NatB.id Z)

/-- Associators are natural maps. -/
theorem NatB.associator (X Y Z : BalObj A) : NatB Gk Λ vs hv (α_ X Y Z).hom :=
  ⟨(α_ (real Λ X.word) (real Λ Y.word) (real Λ Z.word)).hom,
    ((natΦ Gk Λ vs hv).map_associator X.word Y.word Z.word).trans
      (associator_conj (real_cLet X.word) (real_cLet Y.word) (real_cLet Z.word))⟩

/-- Left unitors are natural maps. -/
theorem NatB.leftUnitor (X : BalObj A) : NatB Gk Λ vs hv (λ_ X).hom :=
  ⟨(λ_ (real Λ X.word)).hom, ((natΦ Gk Λ vs hv).map_leftUnitor X.word).trans (leftUnitor_conj (real_cLet X.word))⟩

/-- Right unitors are natural maps. -/
theorem NatB.rightUnitor (X : BalObj A) : NatB Gk Λ vs hv (ρ_ X).hom :=
  ⟨(ρ_ (real Λ X.word)).hom, ((natΦ Gk Λ vs hv).map_rightUnitor X.word).trans (rightUnitor_conj (real_cLet X.word))⟩

/-- Inverse associators are natural maps. -/
theorem NatB.associator_inv (X Y Z : BalObj A) : NatB Gk Λ vs hv (α_ X Y Z).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_associator]
  exact (NatB.associator X Y Z).adjoint

/-- Inverse left unitors are natural maps. -/
theorem NatB.leftUnitor_inv (X : BalObj A) : NatB Gk Λ vs hv (λ_ X).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_leftUnitor]
  exact (NatB.leftUnitor X).adjoint

/-- Inverse right unitors are natural maps. -/
theorem NatB.rightUnitor_inv (X : BalObj A) : NatB Gk Λ vs hv (ρ_ X).inv := by
  rw [← (BalObj.monoidalDagger A).adjoint_rightUnitor]
  exact (NatB.rightUnitor X).adjoint

/-- **The realized maps form a closed class.** -/
theorem NatB.map_closed : MapClosed (NatB Gk Λ vs hv) where
  comp := NatB.comp
  id := NatB.id
  eqToHom := NatB.eqToHom
  add := NatB.add
  smul := NatB.smul
  zero := NatB.zero
  adjoint := NatB.adjoint
  tensor := NatB.tensor
  associator := NatB.associator
  leftUnitor := NatB.leftUnitor
  rightUnitor := NatB.rightUnitor

end Realized

end SymPlGH.Decision.Compile.Bal.OddCol
