module

public import SymPlGH.Decision.Spaces.Pair.Realization
public import SymPlGH.Tensor.Symmetry.Exchanged

/-!
# Word functors that relabel letters

See Theorem 45.2: a certificate reads the maps between words as matrices on words in
numbered letters. A `RelabelFunctor` along `σ : L → L'` sends the maps between the readings of
words in the letters `V` (indexed by `L`) to the maps between the readings of the relabelled
words `wmap σ X` in the letters `W` (indexed by `L'`); it is `ℂ`-linear and preserves
composition, identities, adjoints, tensor products of maps, associators and unitors on the nose.

`RelabelFunctor.on` transports a map along identifications of objects with readings of words;
it is linear and preserves composition, identities, adjoints, tensor products and the
coherence maps, whatever proofs of the identifications are used.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

/-- Relabel the letters of a word. -/
@[reducible]
def wmap {L L' : Type} (σ : L → L') : Word L → Word L'
  | .empty => .empty
  | .letter a => .letter (σ a)
  | .tensor X Y => .tensor (wmap σ X) (wmap σ Y)

/-- Renaming a word twice is renaming by the composite. -/
theorem wmap_comp {L L' L'' : Type} (σ : L → L') (τ : L' → L'') :
    ∀ X : Word L, wmap τ (wmap σ X) = wmap (τ ∘ σ) X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => congrArg₂ Word.tensor (wmap_comp σ τ X) (wmap_comp σ τ Y)

/-- Renaming a word by the identity keeps it. -/
theorem wmap_id {L : Type} : ∀ X : Word L, wmap id X = X
  | .empty => rfl
  | .letter _ => rfl
  | .tensor X Y => congrArg₂ Word.tensor (wmap_id X) (wmap_id Y)

/-- Relabelling along an injection is injective. -/
theorem wmap_injective {L L' : Type} {σ : L → L'} (hσ : Function.Injective σ) :
    Function.Injective (wmap σ)
  | .empty, .empty, _ => rfl
  | .letter _, .letter _, h => by
    simp only [wmap, Word.letter.injEq] at h
    rw [hσ h]
  | .tensor X Y, .tensor X' Y', h => by
    simp only [wmap, Word.tensor.injEq] at h
    rw [wmap_injective hσ h.1, wmap_injective hσ h.2]
  | .empty, .letter _, h => by simp [wmap] at h
  | .empty, .tensor _ _, h => by simp [wmap] at h
  | .letter _, .empty, h => by simp [wmap] at h
  | .letter _, .tensor _ _, h => by simp [wmap] at h
  | .tensor _ _, .empty, h => by simp [wmap] at h
  | .tensor _ _, .letter _, h => by simp [wmap] at h

universe u v u' v'

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K']

/-- **A strict functor on words relabelling the letters along `σ`**: from the maps between the
words in the letters `V` to the maps between the relabelled words in the letters `W`,
`ℂ`-linear, preserving composition, identities, adjoints, tensor products of maps, associators
and unitors. -/
structure RelabelFunctor (dK : MonoidalDagger K) (dK' : MonoidalDagger K') {L L' : Type}
    (V : L → K) (W : L' → K') (σ : L → L') where
  map : ∀ {X Y : Word L}, (real V X ⟶ real V Y) →ₗ[ℂ] (real W (wmap σ X) ⟶ real W (wmap σ Y))
  map_id : ∀ X : Word L, map (𝟙 (real V X)) = 𝟙 (real W (wmap σ X))
  map_comp : ∀ {X Y Z : Word L} (f : real V X ⟶ real V Y) (g : real V Y ⟶ real V Z),
    map (f ≫ g) = map f ≫ map g
  map_adjoint : ∀ {X Y : Word L} (f : real V X ⟶ real V Y),
    map (dK.adjoint f) = dK'.adjoint (map f)
  map_tensor : ∀ {X Y X' Y' : Word L} (f : real V X ⟶ real V Y) (g : real V X' ⟶ real V Y'),
    map (X := .tensor X X') (Y := .tensor Y Y') (f ⊗ₘ g) = map f ⊗ₘ map g
  map_associator : ∀ X Y Z : Word L,
    map (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (α_ (real V X) (real V Y) (real V Z)).hom =
      (α_ (real W (wmap σ X)) (real W (wmap σ Y)) (real W (wmap σ Z))).hom
  map_leftUnitor : ∀ X : Word L,
    map (X := .tensor .empty X) (Y := X) (λ_ (real V X)).hom = (λ_ (real W (wmap σ X))).hom
  map_rightUnitor : ∀ X : Word L,
    map (X := .tensor X .empty) (Y := X) (ρ_ (real V X)).hom = (ρ_ (real W (wmap σ X))).hom

variable {dK : MonoidalDagger K} {dK' : MonoidalDagger K'} {L L' : Type} {V : L → K}
  {W : L' → K'} {σ : L → L'}

/-- An identification of a tensor product is the tensor product of the identifications. -/
theorem eqToHom_tensor_eq {C : Type*} [Category C] [MonoidalCategory C] {A A' B B' : C}
    (h₁ : A = A') (h₂ : B = B') (h : A ⊗ B = A' ⊗ B') :
    eqToHom h = eqToHom h₁ ⊗ₘ eqToHom h₂ := by
  subst h₁ h₂; simp

namespace RelabelFunctor

variable (Φ : RelabelFunctor dK dK' V W σ)

/-- The functor on objects identified with readings of words. -/
def on {X Y : Word L} {A B : K} {A' B' : K'} (hA : real V X = A) (hB : real V Y = B)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B') : (A ⟶ B) →ₗ[ℂ] (A' ⟶ B') where
  toFun f := eqToHom hA'.symm ≫ Φ.map (eqToHom hA ≫ f ≫ eqToHom hB.symm) ≫ eqToHom hB'
  map_add' f g := by
    simp only [Preadditive.add_comp, Preadditive.comp_add, map_add]
  map_smul' c f := by
    simp only [Linear.smul_comp, Linear.comp_smul, map_smul, RingHom.id_apply]

/-- The relabelled map between realized words is the image of the map between the transports. -/
theorem on_apply {X Y : Word L} {A B : K} {A' B' : K'} (hA : real V X = A) (hB : real V Y = B)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B') (f : A ⟶ B) :
    Φ.on hA hB hA' hB' f =
      eqToHom hA'.symm ≫ Φ.map (eqToHom hA ≫ f ≫ eqToHom hB.symm) ≫ eqToHom hB' := rfl

/-- The relabelling of maps along trivial identifications is the word functor. -/
theorem on_rfl {X Y : Word L} (f : real V X ⟶ real V Y) :
    Φ.on (X := X) (Y := Y) rfl rfl rfl rfl f = Φ.map f := by
  simp [on_apply]

/-- Relabelling preserves composition. -/
theorem on_comp {X Y Z : Word L} {A B E : K} {A' B' E' : K'} (hA : real V X = A)
    (hB : real V Y = B) (hE : real V Z = E) (hA' : real W (wmap σ X) = A')
    (hB' : real W (wmap σ Y) = B') (hE' : real W (wmap σ Z) = E') (f : A ⟶ B) (g : B ⟶ E) :
    Φ.on hA hE hA' hE' (f ≫ g) = Φ.on hA hB hA' hB' f ≫ Φ.on hB hE hB' hE' g := by
  simp only [on_apply, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (Φ.map _), ← Φ.map_comp]
  simp

/-- Relabelling preserves identities. -/
theorem on_id {X : Word L} {A : K} {A' : K'} (hA : real V X = A) (hA' : real W (wmap σ X) = A') :
    Φ.on hA hA hA' hA' (𝟙 A) = 𝟙 A' := by
  simp [on_apply, Φ.map_id]

/-- Relabelling preserves adjoints. -/
theorem on_adjoint {X Y : Word L} {A B : K} {A' B' : K'} (hA : real V X = A) (hB : real V Y = B)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B') (f : A ⟶ B) :
    Φ.on hB hA hB' hA' (dK.adjoint f) = dK'.adjoint (Φ.on hA hB hA' hB' f) := by
  have e : eqToHom hB ≫ dK.adjoint f ≫ eqToHom hA.symm =
      dK.adjoint (eqToHom hA ≫ f ≫ eqToHom hB.symm) := by
    simp only [dK.adjoint_comp, adjoint_eqToHom, Category.assoc]
  simp only [on_apply, e, Φ.map_adjoint, dK'.adjoint_comp, adjoint_eqToHom, Category.assoc]

/-- Relabelling preserves tensor products of maps. -/
theorem on_tensor {X Y X₂ Y₂ : Word L} {A B A₂ B₂ : K} {A' B' A₂' B₂' : K'}
    (hA : real V X = A) (hB : real V Y = B) (hA₂ : real V X₂ = A₂) (hB₂ : real V Y₂ = B₂)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B')
    (hA₂' : real W (wmap σ X₂) = A₂') (hB₂' : real W (wmap σ Y₂) = B₂')
    (hT : real V (.tensor X X₂) = A ⊗ A₂) (hU : real V (.tensor Y Y₂) = B ⊗ B₂)
    (hT' : real W (wmap σ (.tensor X X₂)) = A' ⊗ A₂')
    (hU' : real W (wmap σ (.tensor Y Y₂)) = B' ⊗ B₂')
    (f : A ⟶ B) (g : A₂ ⟶ B₂) :
    Φ.on hT hU hT' hU' (f ⊗ₘ g) = Φ.on hA hB hA' hB' f ⊗ₘ Φ.on hA₂ hB₂ hA₂' hB₂' g := by
  simp only [on_apply]
  rw [eqToHom_tensor_eq hA hA₂ hT, eqToHom_tensor_eq hB.symm hB₂.symm hU.symm,
    eqToHom_tensor_eq hA'.symm hA₂'.symm hT'.symm, eqToHom_tensor_eq hB' hB₂' hU',
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  rw [show (Φ.map (X := .tensor X X₂) (Y := .tensor Y Y₂)
      ((eqToHom hA ≫ f ≫ eqToHom hB.symm) ⊗ₘ (eqToHom hA₂ ≫ g ≫ eqToHom hB₂.symm))) =
      Φ.map (eqToHom hA ≫ f ≫ eqToHom hB.symm) ⊗ₘ Φ.map (eqToHom hA₂ ≫ g ≫ eqToHom hB₂.symm) from
    Φ.map_tensor _ _]
  simp only [tensorHom_comp_tensorHom]

/-- Relabelling preserves left whiskering. -/
theorem on_whiskerLeft {X Y Y₂ : Word L} {A B B₂ : K} {A' B' B₂' : K'}
    (hA : real V X = A) (hB : real V Y = B) (hB₂ : real V Y₂ = B₂)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B')
    (hB₂' : real W (wmap σ Y₂) = B₂')
    (hT : real V (.tensor X Y) = A ⊗ B) (hU : real V (.tensor X Y₂) = A ⊗ B₂)
    (hT' : real W (wmap σ (.tensor X Y)) = A' ⊗ B') (hU' : real W (wmap σ (.tensor X Y₂)) = A' ⊗ B₂')
    (g : B ⟶ B₂) :
    Φ.on hT hU hT' hU' (A ◁ g) = A' ◁ Φ.on hB hB₂ hB' hB₂' g := by
  rw [← id_tensorHom, Φ.on_tensor hA hA hB hB₂ hA' hA' hB' hB₂' hT hU hT' hU', Φ.on_id,
    id_tensorHom]

/-- Relabelling preserves right whiskering. -/
theorem on_whiskerRight {X X₂ Y : Word L} {A A₂ B : K} {A' A₂' B' : K'}
    (hA : real V X = A) (hA₂ : real V X₂ = A₂) (hB : real V Y = B)
    (hA' : real W (wmap σ X) = A') (hA₂' : real W (wmap σ X₂) = A₂')
    (hB' : real W (wmap σ Y) = B')
    (hT : real V (.tensor X Y) = A ⊗ B) (hU : real V (.tensor X₂ Y) = A₂ ⊗ B)
    (hT' : real W (wmap σ (.tensor X Y)) = A' ⊗ B') (hU' : real W (wmap σ (.tensor X₂ Y)) = A₂' ⊗ B')
    (f : A ⟶ A₂) :
    Φ.on hT hU hT' hU' (f ▷ B) = Φ.on hA hA₂ hA' hA₂' f ▷ B' := by
  rw [← tensorHom_id, Φ.on_tensor hA hA₂ hB hB hA' hA₂' hB' hB' hT hU hT' hU', Φ.on_id,
    tensorHom_id]

/-- Relabelling sends associators to associators. -/
theorem on_associator {X Y Z : Word L} {A B E : K} {A' B' E' : K'}
    (hA : real V X = A) (hB : real V Y = B) (hE : real V Z = E)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B') (hE' : real W (wmap σ Z) = E')
    (h₁ : real V (.tensor (.tensor X Y) Z) = (A ⊗ B) ⊗ E)
    (h₂ : real V (.tensor X (.tensor Y Z)) = A ⊗ (B ⊗ E))
    (h₁' : real W (wmap σ (.tensor (.tensor X Y) Z)) = (A' ⊗ B') ⊗ E')
    (h₂' : real W (wmap σ (.tensor X (.tensor Y Z))) = A' ⊗ (B' ⊗ E')) :
    Φ.on h₁ h₂ h₁' h₂' (α_ A B E).hom = (α_ A' B' E').hom := by
  subst hA hB hE hA' hB' hE'
  simp only [on_apply, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Φ.map_associator X Y Z

/-- Relabelling sends inverse associators to inverse associators. -/
theorem on_associator_inv {X Y Z : Word L} {A B E : K} {A' B' E' : K'}
    (hA : real V X = A) (hB : real V Y = B) (hE : real V Z = E)
    (hA' : real W (wmap σ X) = A') (hB' : real W (wmap σ Y) = B') (hE' : real W (wmap σ Z) = E')
    (h₁ : real V (.tensor (.tensor X Y) Z) = (A ⊗ B) ⊗ E)
    (h₂ : real V (.tensor X (.tensor Y Z)) = A ⊗ (B ⊗ E))
    (h₁' : real W (wmap σ (.tensor (.tensor X Y) Z)) = (A' ⊗ B') ⊗ E')
    (h₂' : real W (wmap σ (.tensor X (.tensor Y Z))) = A' ⊗ (B' ⊗ E')) :
    Φ.on h₂ h₁ h₂' h₁' (α_ A B E).inv = (α_ A' B' E').inv := by
  rw [← dK.adjoint_associator, Φ.on_adjoint, Φ.on_associator hA hB hE hA' hB' hE',
    dK'.adjoint_associator]

/-- Relabelling sends left unitors to left unitors. -/
theorem on_leftUnitor {X : Word L} {A : K} {A' : K'} (hA : real V X = A)
    (hA' : real W (wmap σ X) = A') (h₁ : real V (.tensor .empty X) = 𝟙_ K ⊗ A)
    (h₁' : real W (wmap σ (.tensor .empty X)) = 𝟙_ K' ⊗ A') :
    Φ.on h₁ hA h₁' hA' (λ_ A).hom = (λ_ A').hom := by
  subst hA hA'
  simp only [on_apply, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Φ.map_leftUnitor X

/-- Relabelling sends right unitors to right unitors. -/
theorem on_rightUnitor {X : Word L} {A : K} {A' : K'} (hA : real V X = A)
    (hA' : real W (wmap σ X) = A') (h₁ : real V (.tensor X .empty) = A ⊗ 𝟙_ K)
    (h₁' : real W (wmap σ (.tensor X .empty)) = A' ⊗ 𝟙_ K') :
    Φ.on h₁ hA h₁' hA' (ρ_ A).hom = (ρ_ A').hom := by
  subst hA hA'
  simp only [on_apply, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Φ.map_rightUnitor X

/-- Relabelling sends inverse left unitors to inverse left unitors. -/
theorem on_leftUnitor_inv {X : Word L} {A : K} {A' : K'} (hA : real V X = A)
    (hA' : real W (wmap σ X) = A') (h₁ : real V (.tensor .empty X) = 𝟙_ K ⊗ A)
    (h₁' : real W (wmap σ (.tensor .empty X)) = 𝟙_ K' ⊗ A') :
    Φ.on hA h₁ hA' h₁' (λ_ A).inv = (λ_ A').inv := by
  rw [← dK.adjoint_leftUnitor, Φ.on_adjoint, Φ.on_leftUnitor hA hA', dK'.adjoint_leftUnitor]

/-- Relabelling sends inverse right unitors to inverse right unitors. -/
theorem on_rightUnitor_inv {X : Word L} {A : K} {A' : K'} (hA : real V X = A)
    (hA' : real W (wmap σ X) = A') (h₁ : real V (.tensor X .empty) = A ⊗ 𝟙_ K)
    (h₁' : real W (wmap σ (.tensor X .empty)) = A' ⊗ 𝟙_ K') :
    Φ.on hA h₁ hA' h₁' (ρ_ A).inv = (ρ_ A').inv := by
  rw [← dK.adjoint_rightUnitor, Φ.on_adjoint, Φ.on_rightUnitor hA hA', dK'.adjoint_rightUnitor]

end RelabelFunctor

end SymPlGH.Decision.Spaces.Pair
