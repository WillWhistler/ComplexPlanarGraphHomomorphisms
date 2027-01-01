module

public import SymPlGH.Decision.Spaces.Pair.Realization
public import SymPlGH.Decision.Spaces.Pair.BalStrictify

@[expose] public section

attribute [local simp] Function.swap

/-!
# Changing the letters of the balanced word category along unitary isomorphisms

See Section 43.
Unitary isomorphisms of bimodules `v g : A₀ g ≅ A₁ g` extend to unitary isomorphisms of the balanced
products of every word (`swapIso`); a word functor into the balanced word category on the letters
`A₀`, conjugated by them, is a word functor into the balanced word category on the letters `A₁`
(`wfSwap`). It lets one letter of a realized shape be replaced by an isomorphic bimodule in other
coordinates.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open BimWordRealization (adj_comp adj_adj adj_tensorHom)

universe u v

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
variable {L : Type} (c : L → ℕ) {A₀ A₁ : ℕ → BimCat F} (v : ∀ g, A₀ g ≅ A₁ g)

/-- The letters `c l` of the balanced word category on the letters `A`. -/
abbrev cLet (A : ℕ → BimCat F) (l : L) : BalObj A := ⟨.letter (c l)⟩

/-- **The isomorphism of the balanced products of a word** induced by the letters. -/
def swapIso : ∀ X : Word L, (real (cLet c A₀) X).bo ≅ (real (cLet c A₁) X).bo
  | .empty => Iso.refl _
  | .letter l => v (c l)
  | .tensor X Y => tensorIso (swapIso X) (swapIso Y)

/-- Unitary isomorphisms of bimodules. -/
def UnitaryIsos : Prop := ∀ g, adj (v g).hom = (v g).inv

variable {c v} in
/-- The swap isomorphism of every word is unitary. -/
theorem swapIso_unitary (hv : UnitaryIsos v) :
    ∀ X : Word L, adj (swapIso c v X).hom = (swapIso c v X).inv
  | .empty => BimHom.ext Matrix.conjTranspose_one
  | .letter l => hv (c l)
  | .tensor X Y => by
    change adj ((swapIso c v X).hom ⊗ₘ (swapIso c v Y).hom) = (swapIso c v X).inv ⊗ₘ (swapIso c v Y).inv
    rw [adj_tensorHom, swapIso_unitary hv X, swapIso_unitary hv Y]

variable {c v} in
/-- The adjoint of the inverse swap isomorphism is the swap isomorphism. -/
theorem swapIso_unitary' (hv : UnitaryIsos v) (X : Word L) :
    adj (swapIso c v X).inv = (swapIso c v X).hom := by
  rw [← swapIso_unitary hv, adj_adj]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {V : L → C}

variable (Φ : WordFunctor d (BalObj.monoidalDagger A₀) V (cLet c A₀))

/-- The conjugated map. -/
def swapMap {X Y : Word L} (f : real V X ⟶ real V Y) :
    (real (cLet c A₁) X).bo ⟶ (real (cLet c A₁) Y).bo :=
  (swapIso c v X).inv ≫ BalObj.hom (Φ.map f) ≫ (swapIso c v Y).hom

variable {c v} in
/-- **A word functor into the balanced word category on isomorphic letters.** -/
def wfSwap (hv : UnitaryIsos v) : WordFunctor d (BalObj.monoidalDagger A₁) V (cLet c A₁) where
  map {X Y} :=
    { toFun := fun f => swapMap c v Φ f
      map_add' := fun f g => by
        change swapMap c v Φ (f + g) = swapMap c v Φ f + swapMap c v Φ g
        simp only [swapMap, map_add]
        change (swapIso c v X).inv ≫ (BalObj.hom (Φ.map f) + BalObj.hom (Φ.map g)) ≫ (swapIso c v Y).hom = _
        rw [Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun r f => by
        change swapMap c v Φ (r • f) = r • swapMap c v Φ f
        simp only [swapMap, map_smul]
        change (swapIso c v X).inv ≫ (r • BalObj.hom (Φ.map f)) ≫ (swapIso c v Y).hom = _
        rw [Linear.smul_comp, Linear.comp_smul] }
  injective {X Y} f g h := by
    apply Φ.injective
    have h' : swapMap c v Φ f = swapMap c v Φ g := h
    have := congrArg (fun k => (swapIso c v X).hom ≫ k ≫ (swapIso c v Y).inv) h'
    simpa [swapMap] using this
  map_id X := by
    change swapMap c v Φ (𝟙 _) = 𝟙 (real (cLet c A₁) X).bo
    simp only [swapMap, Φ.map_id]
    change (swapIso c v X).inv ≫ 𝟙 _ ≫ (swapIso c v X).hom = _
    simp
  map_comp f g := by
    change swapMap c v Φ (f ≫ g) = swapMap c v Φ f ≫ swapMap c v Φ g
    simp only [swapMap, Φ.map_comp]
    change _ ≫ (BalObj.hom (Φ.map f) ≫ BalObj.hom (Φ.map g)) ≫ _ = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  map_adjoint f := by
    change swapMap c v Φ (d.adjoint f) = adj (swapMap c v Φ f)
    simp only [swapMap, Φ.map_adjoint, adj_comp, swapIso_unitary hv, swapIso_unitary' hv, Category.assoc]
    rfl
  map_tensor {X Y X' Y'} f g := by
    change swapMap c v Φ (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) =
      swapMap c v Φ f ⊗ₘ swapMap c v Φ g
    simp only [swapMap, Φ.map_tensor]
    change ((swapIso c v X).inv ⊗ₘ (swapIso c v X').inv) ≫
        (BalObj.hom (Φ.map f) ⊗ₘ BalObj.hom (Φ.map g)) ≫ ((swapIso c v Y).hom ⊗ₘ (swapIso c v Y').hom) = _
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  map_associator X Y Z := by
    change swapMap c v Φ (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z)) (α_ _ _ _).hom =
      (α_ (real (cLet c A₁) X).bo (real (cLet c A₁) Y).bo (real (cLet c A₁) Z).bo).hom
    simp only [swapMap, Φ.map_associator]
    change (((swapIso c v X).inv ⊗ₘ (swapIso c v Y).inv) ⊗ₘ (swapIso c v Z).inv) ≫
        (α_ (real (cLet c A₀) X).bo (real (cLet c A₀) Y).bo (real (cLet c A₀) Z).bo).hom ≫
        ((swapIso c v X).hom ⊗ₘ ((swapIso c v Y).hom ⊗ₘ (swapIso c v Z).hom)) = _
    rw [associator_naturality_assoc]
    simp only [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.comp_id]
  map_leftUnitor X := by
    change swapMap c v Φ (X := .tensor .empty X) (Y := X) (λ_ _).hom = (λ_ (real (cLet c A₁) X).bo).hom
    simp only [swapMap, Φ.map_leftUnitor]
    change (𝟙 _ ⊗ₘ (swapIso c v X).inv) ≫ (λ_ (real (cLet c A₀) X).bo).hom ≫ (swapIso c v X).hom = _
    rw [MonoidalCategory.id_tensorHom, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  map_rightUnitor X := by
    change swapMap c v Φ (X := .tensor X .empty) (Y := X) (ρ_ _).hom = (ρ_ (real (cLet c A₁) X).bo).hom
    simp only [swapMap, Φ.map_rightUnitor]
    change ((swapIso c v X).inv ⊗ₘ 𝟙 _) ≫ (ρ_ (real (cLet c A₀) X).bo).hom ≫ (swapIso c v X).hom = _
    rw [MonoidalCategory.tensorHom_id, rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

end SymPlGH.Decision.Spaces.Pair
